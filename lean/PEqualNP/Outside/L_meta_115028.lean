import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115028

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
def dom : Nat := 0xaa00000000000000aa00
def goal : Nat := 0xa8000000000000008000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (11, 15), (11, 75), (13, 15), (13, 77), (73, 75), (73, 77), (9, 15), (9, 75), (9, 77), (11, 79), (13, 79), (73, 79),
  (9, 79)]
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
def dom : Nat := 0xff000000000000000000
def goal : Nat := 0xe8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4), (0xff00ff00ff00ff00, 56)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction1
namespace Restriction2
def dom : Nat := 0xff000000ff000000000000000000
def goal : Nat := 0xea000000e8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958106549077934080, 73, 105)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xff00ff000000000000000000
def goal : Nat := 0xea00e8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xaaaa000000000000aaaa
def goal : Nat := 0xa8000000000000008000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(802802302087839686371840, 7, 15)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xffff0000000000000000
def goal : Nat := 0xe8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 63), (0xcccccccccccccccc, 62), (0xf0f0f0f0f0f0f0f0, 60)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xcccccccc0000000000000000
def goal : Nat := 0xc888c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (67, 75), (67, 83), (70, 78), (71, 79), (71, 87), (74, 75), (74, 78), (82, 83), (86, 87), (86, 94), (90, 91), (90, 94),
  (66, 75), (66, 78), (66, 79), (66, 83), (66, 87), (66, 91), (66, 94), (67, 95), (70, 95), (71, 95), (74, 95), (82, 95),
  (86, 95), (90, 95), (66, 95)]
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
end Restriction6
namespace Restriction7
def dom : Nat := 0xf0f0f0f00000000000000000
def goal : Nat := 0xe0a0e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeaaae8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (65, 81), (67, 75), (67, 83), (69, 77), (69, 85), (70, 78), (71, 79), (71, 87), (73, 75), (73, 77), (73, 89), (74, 75),
  (74, 78), (76, 77), (76, 78), (80, 81), (82, 83), (84, 85), (86, 87), (86, 94), (88, 89), (90, 91), (90, 94), (92, 93),
  (92, 94), (64, 75), (64, 77), (64, 78), (64, 79), (64, 81), (64, 83), (64, 85), (64, 87), (64, 89), (64, 91), (64, 93),
  (64, 94), (65, 95), (67, 95), (69, 95), (70, 95), (71, 95), (73, 95), (74, 95), (76, 95), (80, 95), (82, 95), (84, 95),
  (86, 95), (88, 95), (90, 95), (92, 95), (64, 95)]
def dictW : Nat → Nat
  | 0 => 0xff00ff000000000000000000f0f0f0f00000000000000000cccccccc0000000000000000c0c0c0c00000000000000000aaaaaaaa00000000000000008888888800000000000000005555555500000000000000000f0f0f0f0000000000000000
  | 1 => 0xffff55550000000000000000ffff00000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x370000003ef8009000000031bff23ffffff04166c7ffe719f07
  | 1 => 0x70e0000f83f80264e00063983e0a968000da31cc10300000c00e0
  | 2 => 0x3ff23ffffff040fe00001ff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xffff7fb5bd7efffff9548942718000201290a0400000662318d07
  | 1 => 0xfffff0ffc3fb57fffe67739cbe3fffeab6dab3cdffff1194c50e0
  | 2 => 0x3fffffd3ffa96bfffffe1ff8495
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x976535
  | 5, 0 => 0x87654368765316087530587653260876515
  | 6, 0 => 0x876535
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0x8c75fb94
  | 5, 0 => 0xfd6ad4e6689dfa8c618a00e92f712e282182753b
  | 6, 0 => 0x22cfbbc8
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x78381a2f28120b9522cfbbc80b3159c5
  | 5, 0 => 0xc5afca76b1009e93accf61499701c643941f5657909909869040286e8f85ef42874b0ccc814d988f6e345c5169e718644b5adc3541444c4437eb9ab12527c49a22cfbbc81eaf78d80b28ec4a04b73a70
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xb2
  | 5, 0 => 0x9908101504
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
def facts : List SliceFact := [(Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 4), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 10, 4, 96, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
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
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00ea00ea00e8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 73, 89)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xea000000e8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(5172014450135379411238308607426560, 67, 75)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xcccccccccccccccc0000000000000000
def goal : Nat := 0xc8c8c800c888c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(272225893473368240759288215870579408896, 86, 118)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0e0e000e0a0e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction11.lower
end Restriction12
namespace Restriction13
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeaeaea00eaaae8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (65, 81), (67, 75), (67, 83), (69, 77), (69, 85), (70, 78), (71, 79), (71, 87), (73, 75), (73, 77), (73, 89), (73, 105),
  (74, 75), (74, 78), (76, 77), (76, 78), (80, 81), (82, 83), (84, 85), (86, 87), (86, 94), (86, 118), (88, 89), (90, 91),
  (90, 94), (92, 93), (92, 94), (97, 105), (97, 113), (99, 107), (99, 115), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111),
  (103, 119), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (112, 113), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (64, 75), (64, 77), (64, 78), (64, 79), (64, 81), (64, 83), (64, 85), (64, 87),
  (64, 89), (64, 91), (64, 93), (64, 94), (64, 105), (64, 107), (64, 109), (64, 110), (64, 111), (64, 113), (64, 115), (64, 117),
  (64, 118), (64, 119), (64, 121), (64, 123), (64, 125), (64, 126), (65, 127), (67, 127), (69, 127), (70, 127), (71, 127), (73, 127),
  (74, 127), (76, 127), (80, 127), (82, 127), (84, 127), (86, 127), (88, 127), (90, 127), (92, 127), (97, 127), (99, 127), (101, 127),
  (102, 127), (103, 127), (104, 127), (106, 127), (108, 127), (112, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (64, 127)]
def dictW : Nat → Nat
  | 0 => 0x505050505050505000000000000000003f3f3f3f3f3f3f3f000000000000000033ff33ff33ff33ff0000000000000000333333333333333300000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff000000000000000000005555000055550000000000000000
  | 1 => 0x888888888888888800000000000000008800880088008800000000000000000080808080808080800000000000000000707070707070707000000000000000005f5f5f5f5f5f5f5f000000000000000055ff55ff55ff55ff00000000000000005555555555555555000000000000000055005500550055000000000000000000
  | 2 => 0xc0c0c0c0c0c0c0c00000000000000000c000c000c000c0000000000000000000bbbbbbbbbbbbbbbb0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaa8888aaaa88880000000000000000aa00aa00aa00aa000000000000000000a8a8a8a8a8a8a8a80000000000000000a0a0a0a0a0a0a0a00000000000000000
  | 3 => 0xeaeaeaeaeaeaeaea0000000000000000eaaaeaaaeaaaeaaa0000000000000000ea00ea00ea00ea000000000000000000e8e8e8e8e8e8e8e80000000000000000e0e0e0e0e0e0e0e00000000000000000cccccccccccccccc0000000000000000cc00cc00cc00cc000000000000000000c8c8c8c8c8c8c8c80000000000000000
  | 4 => 0xf8f8f8f8f8f8f8f80000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0c0c0f0f0c0c00000000000000000f0f0a0a0f0f0a0a00000000000000000f000f000f000f0000000000000000000eeeeeeeeeeeeeeee0000000000000000eeaaeeaaeeaaeeaa0000000000000000ecececececececec0000000000000000
  | 5 => 0xff00ff00ff00ff000000000000000000ff00f000ff00f0000000000000000000ff00aa00ff00aa000000000000000000fcfcfcfcfcfcfcfc0000000000000000fc00fc00fc00fc000000000000000000fafafafafafafafa0000000000000000faaafaaafaaafaaa0000000000000000fa00fa00fa00fa000000000000000000
  | 6 => 0xffffaaaaffffaaaa0000000000000000ffffaa00ffffaa000000000000000000ffffa000ffffa0000000000000000000ffff8888ffff88880000000000000000ffff5555ffff55550000000000000000ffff5500ffff55000000000000000000ffff0f0fffff0f0f0000000000000000ffff0000ffff00000000000000000000
  | 7 => 0xffffffff000000000000000000000000fffffc00fffffc000000000000000000fffff0f0fffff0f00000000000000000fffff000fffff0000000000000000000ffffccccffffcccc0000000000000000ffffcc00ffffcc000000000000000000ffffc0c0ffffc0c00000000000000000ffffc000ffffc0000000000000000000
  | 8 => 0xffffffffaaaa88880000000000000000ffffffffa8a8a8a80000000000000000ffffffffa0a0a0a00000000000000000ffffffff888888880000000000000000ffffffff880088000000000000000000ffffffff808080800000000000000000ffffffff550055000000000000000000ffffffff000055550000000000000000
  | 9 => 0xffffffffff00f0000000000000000000fffffffffc00fc000000000000000000ffffffffcc00cc000000000000000000ffffffffc000c0000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb6c6cd8fffffff39ce079c33f078e3e3c7fffffff07c1ff83f00ff81fe03ffffffff003fff800ffff81d00323ffffff003e60000f020
  | 1 => 0x49113220000000c6306063cc020ffcfdf9ffffffffffe1ffc7ff1fdf7f7effffffffcff3ffe7fcfffdb4b5697ffffffce7219e45cf19
  | 2 => 0xffd7ffaffffffffffe67fffff27ffffff7fffffffffffffffff0ffffd1ff23fffffffffe607fff02071c1c300000000f83e007c0f000
  | 3 => 0x24004800000000018600000c60000000000000000000000000000020004000000000018000000c049193230000000c6307863cc038
  | 4 => 0x24004800000000018600000c6000000800000000000000000f00002c005800000000019e00000de0028005000000000019800000d8
  | 5 => 0x3020600000000001e003800e0000000000000000000000000000db6f56dfffffffce739fe45cfdf002e00dc00000000019f8000fdf
  | 6 => 0x3820700000000001f803800f824b4a968000000318de61ba30e620808100000000300c001803000003420680000000001e603800e6
  | 7 => 0x3e20fc0000000001ff8380fff002e00dc00000000019f8000fdf000000800000000000000000f00003c20780000000001fe03800fe
  | 8 => 0x41010200000000c03000600c00024bea9fc000000318dff9ba3fff20ae81dc000000300d9f9803fdf24bca978000000318dfe1ba30fe
  | 9 => 0x493d3278000000c631fe63cc0fe49393270000000c631f863cc0f848313060000000c601e063c00e048293050000000c6019863c00d8
  | 10 => 0x61818300000000f03c00780f000493f32fc000000c631ffe3ccfff412f02dc000000c0319fe00cfdf41010280000000c03000600cf00
  | 11 => 0x71c1c380000000f83e007c0ff007101c200000000f830007c0c0007001c080000000f800007c00f006dbdbb78000000f7bdfe7bef0fe
  | 12 => 0xffd1ff23fffffffffe607fff0207fc1ff00000000fffe007fff000fec7fd8fffffffffce07fff3f077e01fc00000000ffc0007ff0000
  | 13 => 0x7e2ffcdc000000ffc19ffff0fdf7e01fc80000000ffc0007ff0f007e01fc00000000ffc0007ff00007e25fc48000000ffc1867ff00c6
  | 14 => 0x7eb5fd68000000ffcde67ff30e67e81fd00000000ffcc007ff30007e31fc60000000ffc1e07ff00e07e01fc00000000ffc0007ff0000
  | 15 => 0x7ffe0000000000ffffff80000007f81ff00000000fffc007fff0007f39fe70000000fff1f87ffc0f87f01fe00000000fff0007ffc000
  | 16 => 0x7ffe0000000000ffffff80000007ffe0040000000ffffff80000c07fffc300000000fffffffc0f000fffe0323ffffffffffff800f020
  | 17 => 0x7ffe0048000000ffffff80000c67ffe0058000000ffffff80000de7ffe0050000000ffffff80000d87ffe0048000000ffffff80000c6
  | 18 => 0x7fffc200000000fffffffc0c0007fff8300000000fffffff80f0007ffe8100000000ffffff98030007ffe0000000000ffffff8000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc6333118c6078c31d07000000003e00f007c15502f00950000000001f00f003eaa800fb6a00000000008004002820000a020
  | 1 => 0x2108804a52860530a02000000001ce77735ad61fac75f1f000000017e55f24fd35da6f4e9d000000014a55524a5219a454e19
  | 2 => 0x2d6bb35bdee67df3bd27000000023e88f4a7e97553fa0b500000002108804a52860530a02000000002008804a02820510a020
  | 3 => 0xfffffffca522a910858608a11c6fffffffc8122091004820801142fffffffc21008800018000800c00000000318cc46e73878734e238
  | 4 => 0xfffffffdef27f95ac5972cf15d7fffffffdc1770b58168aac05f4afffffffdad66eb52959e28e53defffffffd2944ca42119820c42d8
  | 5 => 0xfffffffe31888ca529e0538a0e0fffffffe01880ca028a0510a060fffffffdef77fb5ad79facf5fdffffffffdef77fb5ad79facf5fdf
  | 6 => 0xffffffff39cccee739f873ce2f8fffffffeb5aaadb5ade65bab1e6fffffffe81aa0db02ca2590b162fffffffeb5aaadb5ade65bab1e6
  | 7 => 0xfffffffffffffffffffffffffffffffffffeffffffaffbffdfffffffffffffc1ff0ff83eaafd0ff6affffffffbdeeeff7bdfe7bef3fe
  | 8 => 0xffffffff01cc0ee038a8710e268fffffffffffffffffffffffffffffffffffeffffffaffbffdfffffffffffffbdeeeff7bdfe7bef3fe
  | 9 => 0xffffffffbdeeeff7bdfe7bef3feffffffff39cccee739f873ce2f8ffffffff398ccce729f073ca0f0ffffffff394ccae711d873c42d8
  | 10 => 0xffffffff81ee0ff03caa790f36afffffffffffffffffffffffffffffffffffeffffffaffbffdfffffffffffffc1ff0ff83eaafd0ff6a
  | 11 => 0xffffffffc1ff0ff83eaafd0ff6affffffffc1cf0ef838a87d0e668ffffffffc17f0bf8168afd05f4affffffffbdeeeff7bdfe7bef3fe
  | 12 => 0xfffffffffe8ff4ffe9757ffa4b5fffffffffe8ff4ffe9757ffa4b5fffffffffe3ff1ffc757fff1d97fffffffffe0ff0ffc1557ff0495
  | 13 => 0xffffffffff7ffbffd7dffff5fdfffffffffff7ffbffd7dffff5fdfffffffffff4ffaffd1dd7ff46ddffffffffff2ff9ffc5d77ff15d7
  | 14 => 0xffffffffffaffdffedf77ffb5f7ffffffffffaffdffedf77ffb5f7ffffffffff8ffcffe9f57ffa4f5ffffffffff8ffcffe9f57ffa4f5
  | 15 => 0xfffffffffff000ffffff8200800ffffffffffeffffffdff7fff7ffffffffffffcffefff9fd7ffe6fdffffffffffcffefff9fd7ffe6fd
  | 16 => 0xfffffffffff209ffffff8a01942fffffffffff088ffffff82808c0fffffffffff804ffffffd30a820fffffffffff004ffffff820a820
  | 17 => 0xfffffffffff7f9ffffffaef1dd7fffffffffff6ebffffffaae5bdefffffffffff4caffffffa2c4ad8fffffffffff2a9ffffff8aa19c6
  | 18 => 0xffffffffffff0effffffff0ee68fffffffffffe0ffffffffb0fb6afffffffffffa0dffffffdb0b962fffffffffff80cffffffd30a860
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x8cc179f4
  | 4, 0 => 0x1fbc5e60a2bf60bce14588c17a63eb1982f2e515fb05e7c8ac460bd3a257ef979728b1182f365164b05e6ca2ca60bcb945
  | 5, 0 => 0x7ec131d3451a0305e98d1467ec179828419fb25e98d14684c17a634519fb05e98f1a686c17a634519fb05ea901068cc17a634519fb05eb0f94696c17a63451a2305e9cd14688c17a64451a4ba5e98d1467ef97a63451a4305e98d14682c17a63451a4b05e99114688c17a6443da3b05e98d1467ec179b32519fb05e68a0c688c17a62e51a4b05e98b94694c17a634519fb05e5ca1167ed57a634519fb04c84d1267ec17a63e3d9fbc5e68b9467ee97a644519fb05e9d1146
  | 5, 1 => 0x7ee17a634519fb05eacb946
  | 6, 0 => 0xfd7a628100b3f60bd19a2e51c04960bd31a28cfd82f345ca1077ec17a634503bbf60bd31a2845dfb660bd31a28efd82f4c6cd14700fd8284c68a3007ec17ac2e51803f60bcd9a28c01fb0345018267ed182f4c68a3bf76c17a62e51dfb05e98d1416efd82f4c90d1477ec17a634509bbf60bd4263451dfb05eb931a28efd82f4c68a9477ecd82f4c68a3bf60bd39a283ddfb05e991141ef1582f4c68a1077ec17a6345073808ac17a634519fb05e98d141aefd8b05e98d1477ec17a64a68a3bf6098d192849e4b05e98d1928e01fba5e98d146
  | 6, 1 => 0xfd82f5698d14700fd8263424133f60bd31a2c51c03f4c68a0202cfd82f5a98d1477ec17a6345033bf60bd31a2829c03f60bd32028cfd82f5298d14700fd82f28101b007ec17aa34419fba5e98d1928efd82f4c7cd14700fd7a634240b3f60bd3223251dfb960bd31a28efd82f4c68a08700fd82f4c24233f78c17a63451dfb05e98d140aefd82f4c68a007
  | 7, 0 => 0x1fb05e98d1928efd82f4c68a0477ec17a634504b807ec131a28099fb05e9911a28efd82f4c68b94700fd82f4c684b3f60bd6263451dfb05e98d1424e01faf4c68a0167edd82f4c68a3bf7ac17a63451c03f60bd31408cfd82f4c68a0f7
  | 8, 0 => 0x1fb05e98d146
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x832d8e00
  | 4, 0 => 0x81fbcd5880a0340c712ff3555baab5244fb5ea1a4ccefb813dc8774018122dff105c38bd0f6bed97
  | 5, 0 => 0xdf7a3fdad3ebc256d3be1a3dc7d92643b7546ec3aaa575f7a9bd3c2793b72d158e0a77cd8140f21980f6f67d7c914529718cd5986a133ad4674934b66740f1ed6314b89961d05f586016285a5f933f745e53fb0c5c6556985405724e52870ff149ad1a7941f7253734b82ef02833113e22ceb16b21913a051fd60f3a1fb50b9c094dfd6b046a5110
  | 6, 0 => 0xf93803afef8e932fcf9f8124ceb8a3b2ce3371ffc9e893c2c480f836c3e132e0b692f57eb5580abaad013c87aaea2b7eaad909f3a887e7ada33c79059c88fbaf9854aaeb8041276a7c9cf3556fff5997644507ed5f6b37ed569f55cb5693d8a2550dad075307bb3f4d7f52974387f8fa3c272c66331b9dae2ecac6282b779e7824a5767f244404ce23f5c29b23c450271fcb35da1b5e6d211b2931cf1a728e0b19992de31966636f18b956b915ef509b15cf40450f48b5ec0d2490420cfe4fee0bae98a509a12c780395d94c012f6d87004e9699
  | 7, 0 => 0x9a3d12339570bb8b82c3506182b066417aaea52f5d128af25c7faa3c541707814107d8883ba9babf2cd8dda71813c5981362fa7c0cefe9c9
  | 8, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xccea88de91f2daf9355b1620
  | 5, 0 => 0xfd5da977fb7c5932efa17d4ed71c070acb22b99ecad053afc3e132e0b637c86b9e732cdc8e187f9282f4a53682c4fa447ce1e2e17bad6d5b77174bbb5ec42af95a4e816c59989d7157f219ff4efc7ed140ab8fd93ad8936c3a02da0d369ec54b331b9dae30a345722b81cba02b779e782801e607240ff03520a2b2961d483cce1b0edced1a973f99159e08260fb46ae30ddf679c09f0d3e306fd5f4f04f1abf004bfb5ff023461cd01160fa1004e9699
  | 6, 0 => 0x9b4118e1998d69fa9570bb8b95231b678d93e2e28a8978528499952583fe608d83e0393982c3506181f9c0ec7e95fb4b7e832c367d655db7781d5c31744c7f0371b96b8571756e7e6abdfa626960e1146814ce7e609d0e645bed38c451b6e7194faf81294e4911e446d9ab2e46c70034469487e94474e55e431d4bc242947e274191dcd84111efac3f7a54163f7774333c61a32c3b51cf5539aeb8e8383f62ba380059d02f0fbcdc2c79dc412b862b142a1f6798281bb13323a270e6237f80f322f24b18227ab9b220875f1a1ec3e0f71db02b811d3f22fa14db623012b537ef119da21d0d7094760c1a782c0b10e4040ab03b970622d9a500a3bc5a00141144
  | 6, 1 => 0xf8aaa4eaf553222ef45f6b81f32b67d7efa17d4eed103450e4cd3ddfdf8d7722dbb08cd0d71f0508d6dac616d50839f5ce1bc55cc414f9b2c10f8ab3bbb2f9c5b629597db2a5a02faf11787aab018ff7a91d1ed4a8113b9da3f9d106a20e1cdea0f9aeb49e76a54e
  | 7, 0 => 0xf553222ef49f80c6efa17d4ec51de0f9bed5b13ebea7fe26b1be7e3fa34381328b06a4688782eb1a815f13d5808f4afe6abdfa6253918ac24e6626c94459b3f03e738ef72721ad5314b0c4af
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x320402a264900800c4102
  | 5, 0 => 0x30040800000000000000400000008000000100000001800000040019220200000010000000080000003000000060000000c0000000800c8100000000020000000c000000000000004000000080032440400000000000000100000008004144040000001800000030020a202000000080000001800000030000000600000000006208000000000000000060032440400640810000000200000004000000100064081000c5101
  | 6, 0 => 0x108200000000100000001800000030000000400000008006408000101100000000000000840000000000000000200000002000000080000001800000010000000600000004000000080000001000000000002840000000018000e1000018820000000008000000000000000000000060000000000000008000000300000006000284000000002000021000000000600000004008088000000002001902040000001000000008000210000000008000000040060080000000030000000200000010006488080000004000000060000000800000010000000200000000000000080000002000000020002420000000010000000100084100
  | 6, 1 => 0x18000000200000002000000000000000000000000000000400000008000000000000000000000020000000c00000008000000000000002000000100000000800c010200000008000000100000000800000030000000600200400000000180000002
  | 7, 0 => 0x80000001000000000000000000000000000000000000001000000000000000400000010000000000000002000000040000000000000000000000000000008000000000000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 34
  | 6 => 53
  | 7 => 14
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 3
  | 5 => 44
  | 6 => 90
  | 7 => 19
  | _ => 0
def facts : List SliceFact := [(Restriction8.dom, Restriction8.roots, Restriction8.goal, 7), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 6), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 76, 7, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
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
private theorem tagChecked_72 : ∀ i, 72 ≤ i → i < 76 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 4 72 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 76 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 10 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → dat.check 4 i = true := z4_0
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 34 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 53 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 5 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 53 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 2 12 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → dat.check 7 i = true := (range_split z7_0 z7_12)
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
end Restriction13
namespace Restriction14
def dom : Nat := 0xcccccccccccccccc
def goal : Nat := 0xc8c8c800c888c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (3, 19), (6, 14), (7, 15), (7, 23), (10, 14), (11, 15), (11, 27), (11, 43), (18, 19), (22, 23), (22, 30), (22, 54),
  (26, 27), (26, 30), (35, 43), (35, 51), (38, 46), (38, 54), (39, 47), (39, 55), (42, 43), (42, 46), (50, 51), (50, 54),
  (58, 59), (58, 62), (2, 14), (2, 15), (2, 19), (2, 23), (2, 27), (2, 30), (2, 43), (2, 46), (2, 47), (2, 51),
  (2, 54), (2, 55), (2, 59), (2, 62), (3, 63), (6, 63), (7, 63), (10, 63), (11, 63), (18, 63), (22, 63), (26, 63),
  (35, 63), (38, 63), (39, 63), (42, 63), (50, 63), (58, 63), (2, 63)]
def dictW : Nat → Nat
  | 0 => 0x88880000888800008800880088008800808080808080808044444444444444440c0c0c0c0c0c0c0c00cc00cc00cc00cc0000cccc0000cccc00000000cccccccc
  | 1 => 0xc0c0c0c000000000c0c0c000c0c0c000c0c00000c0c00000c000c000c000c0008888888888888888888888888888000088888888000000008888880088888800
  | 2 => 0xc8c8c8c888888888c8c8c8c800000000c8c8c0c0c8c8c0c0c8c80000c8c80000c888c888c888c888c800c800c800c800c0c0c0c0c0c0c0c0c0c0c0c0c000c000
  | 3 => 0xcc88cc88cc88cc88cc88cc00cc88cc00cc00cc00cc00cc00cc00cc00c000c000cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c0c0c0c0
  | 4 => 0xccccc000ccccc000cccc8888cccc8888cccc888800000000cccc0000cccc0000cccc000088880000cccc000000000000ccc0ccc0ccc0ccc0ccc0ccc000000000
  | 5 => 0xcccccccc88880000cccccccc80808080cccccccc00000000cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00cccccc0000000000ccccc0c0ccccc0c0
  | 6 => 0xcccccccccccc0000cccccccccc00cc00cccccccccc000000ccccccccc0c0c0c0ccccccccc000c000cccccccc88888888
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
  | 2, 0 => 0xad02ce47173a9128e37583
  | 3, 0 => 0x91b40b48dd449491c3cb4cec44b4d2b44b4d6a44b489d44a4ba4759495d4474c24758492030b4ca47574
  | 4, 0 => 0xb647912d6d91c44b5b6484c2d7191d44b5b5d5112d6d99d4475b6a9112d6da1d34b5ba47512d6d91d44a59647512d6d8dd44b5b677512d6d91244b5b647552d6d91d44b5b64759156d91f4465b64753456d91d60b591d5912d7091d4495b6b7512d6d91d4485b6c6912d6991d44b5ca474f2d6d91d5d15d627512d6f91d44b5b647502d7391d44b5
  | 4, 1 => 0x2481d44b5b6474e2d7491b44b5
  | 5, 0 => 0xb6489d44b6d6d91d44b6b6c91d44b6b6891d44b6b6475134b6b647512c26b6691d44b6b647512c76b647512c0602d91d44b5b647512c36b6475a44b6b6485d44b6b6475b44b602d7512c15b647512c56b647dd44b6b647512c16b647513cb6b647512c96b647512c46b647512c6602d91d44450247512c05cad91d44b6b6475944b602d9112c25b6475130b602d91d2c35d2d91d44b6c2d91d44b6
  | 6, 0 => 0x2d91d44b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xdaedcdd3cc33f08c84486c4914f5c0d3
  | 3, 0 => 0xf7f75a15f2135900ed4fb66bd8e9af4bd8d0ec2bd60daf71c0846c0eb986413fae77f7658e67f8a76ffb2b5810bc500d
  | 4, 0 => 0xfe0c3a35f6b62c75f5da786df51e18b1e9afb4dee965675fde729ac9d4ea191ccf5a7d66b8159ffcb2221453a0e1a2d59b3f20a88f81fe308bc2db3482f5ab5b824ba0627f7221e17b951e1b7aeb88b578bd900f77cd2841713065596f51f8b36b8590d4546cb85752fb89f34d435c2f393d2d1931d815ec30d563e21249af3611e9cadf07c3db1d03e17cbe
  | 5, 0 => 0xf4519fc1ed0463d0ebf4bc2ccda0e5d4c87c1ab1b6d42b39b06484319c9d3ced96a3fc397b951e1b7b24ad67783b29a27776763c717644996532469b6246ea4b5aa7db3059c2c3ba51f129c14e4dfd864e3aa1c14df369dd40b8f94337bd43182e38145f1590b5fb100d3cd408204e9b074f5c6f05a6f97505351308
  | 6, 0 => 0x7b951e1b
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
end Restriction14
namespace Restriction15
def dom : Nat := 0xcccccccccccccccccccccccccccccccc
def goal : Nat := 0xc8c8c800c888c800c8c8c800c888c000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(272225893536750770755942290686446927872, 11, 75)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e000e0a0e000e0e0e000e0a0c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem lower : Lower dom roots goal 8 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction15.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeaaae80000000000eaaac000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(79228162495817593519834398720, 11, 75)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeaeaea00eaaac000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(14757395258967641292, 12, 14)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xaa000000aa000000aa000000aa00
def goal : Nat := 0xaa000000a8000000aa0000008000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3448009632620783972257949695344640, 9, 41)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal : Nat := 0xaa00aa00aa00a800aa00aa00aa008000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(225968759336048150075525652920171233280, 9, 25)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaaaaa00aaaaa800aaaaaa00aaaa8000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(225972207345681573661799998709552949760, 7, 15)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00e800ea00ea00ea00c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(225972207345681573661799998709552949760, 24, 25)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def goal : Nat := 0xaa000000a8000000aa0000008000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3448009633423586274345789381716480, 7, 15)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xea000000e8000000ea000000c000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478421054147158229952621488810, 40, 41)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction23.lower)
end Restriction24
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaeaea00eaaae800eaeaea00eaaac000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 17), (3, 19), (5, 21), (6, 14), (7, 15), (7, 23), (9, 25), (9, 41), (10, 14), (11, 15), (11, 27), (11, 43),
  (11, 75), (12, 14), (13, 15), (13, 29), (13, 45), (13, 77), (16, 17), (18, 19), (20, 21), (22, 23), (22, 30), (22, 54),
  (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 41), (33, 49), (35, 43), (35, 51), (37, 45), (37, 53), (38, 46),
  (38, 54), (39, 47), (39, 55), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (52, 53),
  (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 81), (67, 75), (67, 83), (69, 77), (69, 85), (70, 78),
  (71, 79), (71, 87), (73, 75), (73, 77), (73, 89), (73, 105), (74, 75), (74, 78), (76, 77), (76, 78), (80, 81), (82, 83),
  (84, 85), (86, 87), (86, 94), (86, 118), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 105), (97, 113), (99, 107),
  (99, 115), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (112, 113), (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 14), (0, 15),
  (0, 17), (0, 19), (0, 21), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 41), (0, 43), (0, 45), (0, 46),
  (0, 47), (0, 49), (0, 51), (0, 53), (0, 54), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (0, 75), (0, 77),
  (0, 78), (0, 79), (0, 81), (0, 83), (0, 85), (0, 87), (0, 89), (0, 91), (0, 93), (0, 94), (0, 105), (0, 107),
  (0, 109), (0, 110), (0, 111), (0, 113), (0, 115), (0, 117), (0, 118), (0, 119), (0, 121), (0, 123), (0, 125), (0, 126),
  (1, 127), (3, 127), (5, 127), (6, 127), (7, 127), (9, 127), (10, 127), (11, 127), (12, 127), (13, 127), (16, 127), (18, 127),
  (20, 127), (22, 127), (24, 127), (26, 127), (28, 127), (33, 127), (35, 127), (37, 127), (38, 127), (39, 127), (40, 127), (42, 127),
  (44, 127), (48, 127), (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (67, 127), (69, 127), (70, 127), (71, 127),
  (73, 127), (74, 127), (76, 127), (80, 127), (82, 127), (84, 127), (86, 127), (88, 127), (90, 127), (92, 127), (97, 127), (99, 127),
  (101, 127), (102, 127), (103, 127), (104, 127), (106, 127), (108, 127), (112, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127),
  (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xffffff00000000000000000000000000ff00ff00000000ffffffff000000000000ffff000000000000ffff000000000000ffff0000000000000000000000000000ff00000000000000ff00000000000000cccc000000000000cccc000000000000aaaa000000000000aaaa0000000000000000ffffffffffffffff
  | 1 => 0x5f5f5f5f000000005f5f5f5f0000000055ff55ff0000000055ff55ff000000005555ffff000000005555ffff000000005555555500000000ffffffff000000003f3f3f3f000000003f3f3f3f000000003333ffff000000003333ffff000000000fff0fff000000000fff0fff0000000000ffffff0000000000ffffff
  | 2 => 0x55ff000055ff000055ff000055ff00005555000055550000ffff0000ffff00003f3f00003f3f00003f3f00003f3f00000fff00000fff00000fff00000fff000000ff000000ff0000ffff0000ffff00000000ffffffff00000000ffffffff00000000ffffff0000000000ffffff0000000000ffffaaaa00000000ffffaaaa
  | 3 => 0xf0000000f0000000f0000000f0000000cccc0000cccc0000cccc0000cccc0000c0c00000c0c00000c0c00000c0c00000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa00000000000000000000aa000000aa000000aa000000aa000000a0a00000a0a00000a0a00000a0a000007777000077770000777700007777
  | 4 => 0xffff0000ff000000ffff0000ff000000ffff0000ff000000ffff000000000000ffff0000aaaa0000ffff0000aaaa0000ffff0000aaaa0000ffff000000000000ffaa0000ffaa0000ffaa0000ffaa0000ff000000ff000000ff000000ff000000ff000000ff0000000000000000000000f0f00000f0f00000f0f00000f0f0
  | 5 => 0xf0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff55ff00ff55ff00ff55ff00ff55ff00ff00ff55ff55ff00ff00ff55ff55ff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 6 => 0x30f030f030f030f030f030f030f030f02aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a22aa22aa22aa22aa22aa22aa22aa22aa0fff0fff0fff0fff0fff0fff0fff0fff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0f0fff0fff0f0f0f0f0fff0fff
  | 7 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f00000000000000003f003f003f003f003f003f003f003f0033ff33ff33ff33ff33ff33ff33ff33ff33337777333377773333777733337777333333ff333333ff333333ff333333ff3333333333ff33ff3333333333ff33ff33333333333333333333333333333333
  | 8 => 0x55aa55aa55aa55aa55aa55aa55aa55aa555555ff555555ff555555ff555555ff5555555555ff55ff5555555555ff55ff555555555555ffff555555555555ffff5555555555555555555555555555555550f050f050f050f050f050f050f050f0444444444444cccc444444444444cccc3fff3fff3fff3fff3fff3fff3fff3fff
  | 9 => 0x800080008000800080008000800080007f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f77ff77ff77ff77ff77ff77ff77ff77ff77777777777777777777777777777777707070707070707070707070707070705f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f005f005f005f005f005f005f005f0055ff55ff55ff55ff55ff55ff55ff55ff
  | 10 => 0xa000a000a000a000a000a000a000a00088ff88ff88ff88ff88ff88ff88ff88ff888888888888888888888888888888888888888888880000888888888888000088888888880088008888888888008800888888008888880088888800888888008800880088008800880088008800880080808080808080808080808080808080
  | 11 => 0xaa80aa80aa80aa808080808080808080aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa00aa000000aa00aa00aa000000aa000000aa000000aa000000aa000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000a0a0a000a0a0a000a0a0a000a0a00000a0a00000a0a00000a0a00000
  | 12 => 0xaaaaaa00aaaaaa00aaaa0000aaaa0000aaaaaa00aaaaaa000000000000000000aaaaa000aaaaa000aaaaa000aaaaa000aaaa8080aaaa8080aaaa8080aaaa8080aaaa2a2aaaaa2a2aaaaa2a2aaaaa2a2aaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaaa0000aaaa0000aaaa0000aaaa0000aa88aa00aa88aa008888000088880000
  | 13 => 0xaaaaaaaaaa00aa000000000000000000aaaaaaaaaa000000aaaaaaaaaa000000aaaaaaaaa0a00000aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaaa000a000aaaaaaaa80808080aaaaaaaa80808080aaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00000000aaaaaaaa00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 14 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaa000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaa00000000
  | 15 => 0xc000c000c000c000c000c000c000c000afaf0f0fafaf0f0fafaf0f0fafaf0f0faaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff0000aaff0000aaff0000aaff0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000
  | 16 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000c0c0c0c0c0c00000c0c0c0c0c000c000c0c0c0c0c000c000c0c0c0c080808080c0c0c0c080808080c0c0c000c0c0c000c0c0c000c0c0c000c0c08080c0c08080c0c08080c0c08080c0c00000c0c00000c0c00000c0c00000c080c080c080c080c080c080c080c080
  | 17 => 0xcccc0000cccc0000cccc0000cccc0000cc88cc88cc88cc88cc88cc88cc88cc88cc44cc44cc44cc44cc44cc44cc44cc44cc00cc00cc00cc00cc00cc00cc00cc00cc000000cc000000cc000000cc000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c888c888c8c8c8c8c888c888c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff
  | 18 => 0xcccccccc88880000cccccccc88880000cccccccc88008800cccccccc88008800cccccccc80808080cccccccc80808080cccccccc44444444cccccccc44444444cccccc00cccccc00cccccc00cccccc00cccc8888cccc8888cccc8888cccc8888cccc8800cccc8800cccc8800cccc8800cccc00cccccc00cccccc00cccccc00cc
  | 19 => 0xcccccccccccccccc0000000000000000cccccccccccc0000cccccccccccc0000cccccccccc88cc88cccccccccc00cc00cccccccccc00cc00cccccccccc00cc00cccccccccc000000cccccccccc000000ccccccccc0c00000ccccccccc0c00000ccccccccc000c000ccccccccc000c000cccccccc88888888cccccccc88888888
  | 20 => 0xeaaaeaaaeaaaeaaac000c000c000c000ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00c000c000c000c000e0e0e0a0e0e0e0a0e0e0e0a0e0e0e0a0dd55dd55dd55dd55dd55dd55dd55dd55d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5ccccccccccccccccccccccccccccccccccccccccccccccccc0c0c0c0c0c0c0c0
  | 21 => 0xeca0eca0eca0eca0eca0eca0eca0eca0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeaeaeaeaaaeaaaeaeaeaeaeaaaeaaaeaeac0c0eaeac0c0eaeac0c0eaeac0c0eaea0000eaea0000eaea0000eaea0000eac0eac0eac0eac0eac0eac0eac0eac0eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
  | 22 => 0xeeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaaeeeeaaaaeeeeaaaacccc0000cccc0000eecccccceecccccceecccccceecccccceeccaa00eeccaa00eeccaa00eeccaa00eeaaee00eeaaee00eeaaee00eeaaee00eeaacc00eeaacc00eeaacc00eeaacc00ee00aa00ee00aa00cc000000cc000000ececa0a0ececa0a0ececa0a0ececa0a0
  | 23 => 0xf000f000f000f000f000f000f000f000f000f000f0000000f000f000f0000000f000f000a000a000f000f000a000a000f000a000f000a000f000a000f000a000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeecccceeeeeeeeeeeeaaaacccccccccccc0000eeeeeeeeeecccccceeeeeeeeeecccccc
  | 24 => 0xf0f0c000f0f0c000f0f0c000f0f0c000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00000f0f08080f0f08080f0f08080f0f08080f0f05050f0f05050f0f05050f0f05050f0f00000f0f00000f0f00000f0f00000f0f00000f0000000f0f00000f0000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 25 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f0f0a0a00000f0f0f0f0a0a00000f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000000000f0f0f0f000000000f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f00000f0f00000
  | 26 => 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f000f0f0f0f0f0f0f000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f000f000f0f0f0f0f0a0f000f0f0f0f0f0a0f000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f000000000f0f0f0f0f0000000f0f0f0f0f0000000
  | 27 => 0xfafaf0f0faaaf000fafaf0f0faaaf000fafa0000faaa0000fafa0000faaa0000faaafaaafaaafaaafaaafaaafaaafaaafaaaf000faaaf000faaaf000faaaf000f888f888f888f888f888f888f888f888f5f55555f5f55555f5f55555f5f55555f0ff00fff0ff00fff0ff00fff0ff00fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 28 => 0xfcfcfcfcfcfcfcfc0000000000000000fcccf000fcccf000fcccf000fcccf000fafafafafafafafa0000000000000000fafafafafafaf0f0fafafafafafaf0f0fafafafafaaafaaafafafafafaaafaaafafafafafa000000fafafafafa000000fafafaaafafafaaafafafaaafafafaaafafafa00fafafa00fafafa00fafafa00
  | 29 => 0xff00c000ff00c000ff00c000ff00c000ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff000000ff000000ff00aa00ff00aa000000000000000000ff00a000ff00a000ff00a000ff00a000ff005500ff005500ff005500ff005500ff000000ff000000ff000000ff000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 30 => 0xff00ff00ea00ea00ff00ff00c000c000ff00ff00c000c000ff00ff00c000c000ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff0000000000ff00ff00aa00aa000000000000000000ff00ff00aa000000ff00ff00aa000000ff00ff00a000a000ff00ff00a000a000ff00ff0055005500ff00ff0055005500
  | 31 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00ff00ff00c000c000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff000000000000000000ff00ff00ff00aa00ff00ff00ff000000ff00ff00ff000000ff00ff00ff000000ff00ff00f0000000ff00ff00f0000000
  | 32 => 0xffaaaaaaffaaaaaaff000000ff000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ff88ff00ff88ff00ff88ff00ff88ff00ff80ff80ff80ff808080808080808080ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff555555555555555555ff555555ff555555ff555555ff555555
  | 33 => 0xffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00aaaaaaaaaaaa0000ffaaffaaffaaaaaaff00ff00ff000000ffaaffaaffaa0000ffaaffaaffaa0000ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00aaaa0000aaaa0000
  | 34 => 0xffff0000ff000000ffff000000000000ffff0000aaaa0000ffff0000aaaa0000ffff0000aaaa0000ffff000000000000ffff000000000000ffff000000000000fff0ff00fff0ff00f0f00000f0f00000ffccffccffccff00cccccccccccc0000ffccff00ffccff00cccc0000cccc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 35 => 0xffff7777ffff7777ffff7777ffff7777ffff55ffffff55ffffff55ffffff55ffffff5555ffff5555ffff5555ffff5555ffff3f3fffff3f3fffff3f3fffff3f3fffff33ffffff33ffffff33ffffff33ffffff00ffffff00ffffff00ffffff00ffffff0000ffff0000ffff0000ffff0000ffff0000ffaa0000ffff0000aaaa0000
  | 36 => 0xffffaa00ffffaa00ffff0000ffff0000ffffaa00ffffaa000000000000000000ffffaa0000000000ffffaa0000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa000ffffa000ffffa000ffffa000ffff8888ffff8888ffff8888ffff8888ffff8080ffff8080ffff8080ffff8080ffff8000ffff8000ffff8000ffff8000
  | 37 => 0xffffaaaaffffaa00ffffaaaaffff0000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaff00aa00ffffaaaaff00aa00ffffaaaaff00aa00ffffaaaa00000000ffffaaaaff00aa00ffff0000ff000000ffffaaaa00000000ffffaaaa00000000ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffffaa0000000000
  | 38 => 0xffffcc88ffffcc88ffffcc88ffffcc88ffffcc00ffffcc00ffffcc00ffffcc00ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc000ffffc000ffffc000ffffc000ffffaaffffffaaffffff00ffffff00ffffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffaaaaffffaa00ffffaaaaffffaa00
  | 39 => 0xffffff00aaaaaa00ffff0000aaaa0000ffffff00aaaa0000ffffff00aaaa0000ffffff0000000000ffff000000000000fffff0f0fffff000fffff0f0fffff000fffff0f0ffffa0a0fffff0f0ffffa0a0fffff000fffff000fffff000fffff000ffffeaeaffffeaeaffffc0c0ffffc0c0ffffccccffffcc00ffffccccffffcc00
  | 40 => 0xffffff00ffffc000ffffff00ffffc000ffffff00ffffaa00ffffff00ffffaa00ffffff00ffffaa00ffffff00ffff0000ffffff00ffff5500ffffff00ffff5500ffffff00ffaaff00ffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffffff00aaaaaa00ffffff00aaaaaa00ffffff00aaaaaa00ffffff0000000000
  | 41 => 0xffffffaaffffffaaffffff00ffffff00ffffffaaffffffaaffffaaaaffffaaaaffffffaa00000000ffffaaaa00000000ffffff55ffffff55ffff5555ffff5555ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00aaaa0000ffffff00ffffff00ffffff0000000000ffffff00ffffff00ffff0000ffff0000
  | 42 => 0xffffffff0000ff00ffffffff0000ff00ffffffff0000f0f0ffffffff0000f0f0ffffffff0000ccccffffffff0000ccccffffffff0000c0c0ffffffff0000c0c0ffffffff0000aaaaffffffff0000aaaaffffffff000055ffffffffff000055ffffffffff00000000ffffffff00000000ffffffc0ffffffc0ffffc0c0ffffc0c0
  | 43 => 0xffffffff80008000ffffffff80008000ffffffff5f5f5f5fffffffff5f5f5f5fffffffff55ff55ffffffffff55ff55ffffffffff55555555ffffffff55555555ffffffff3f3f3f3fffffffff3f3f3f3fffffffff33ff33ffffffffff33ff33ffffffffff00ff00ffffffffff00ff00ffffffffff0000ffffffffffff00000000
  | 44 => 0xffffffffaa00aa000000000000000000ffffffffaa000000ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffa000a000ffffffffa000a000ffffffff88888888ffffffff88888888ffffffff88880000ffffffff88880000ffffffff88008800ffffffff88008800ffffffff80808080ffffffff80808080
  | 45 => 0xffffffffaaaaaa00ffffffffaaaaaa00ffffffffaaaaaa00ffffffffaaaa0000ffffffffaaaaaa00ffffffff00000000ffffffffaaaa8080ffffffffaaaa8080ffffffffaaaa00aaffffffffaaaa00aaffffffffaaaa0000ffffffffaaaa0000ffffffffaa00aa00ffffffffaa00aa00ffffffffaa00aa00ffffffff00000000
  | 46 => 0xffffffffc080c080ffffffffc080c080ffffffffc000c000ffffffffc000c000ffffffffaaffaaffffffffff00ff00ffffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaa0000ffffffffaaaaaaaaffffffff00000000ffffffffaaaaaaaaffff0000aaaa0000ffffffffaaaaaaaa0000000000000000
  | 47 => 0xffffffffeeeeaaaaffffffffcccc0000ffffffffeaeaeaeaffffffffc0c0c0c0ffffffffcccc8888ffffffffcccc8888ffffffffcccc0000ffffffffcccc0000ffffffffcc88cc88ffffffffcc88cc88ffffffffcc00cc00ffffffffcc00cc00ffffffffcc000000ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c0c0c0
  | 48 => 0xffffffffff005500ffffffffff005500ffffffffff000000ffffffffff000000ffffffffff0000000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f000fffffffff0f0f000fffffffff0f00000fffffffff0f00000fffffffff0a0f0a0fffffffff0a0f0a0fffffffff000f000fffffffff000f000
  | 49 => 0xffffffffffaaaaaa0000000000000000ffffffffff55ff55ffffffff55555555ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff000000ffffffffff00ff00ffffffff00000000ffffffffff00c000ffffffffff00c000ffffffffff00aa00ffffffffff00aa00ffffffffff00aa00ffffffffff000000
  | 50 => 0xffffffffffccccccffffffffffccccccffffffffffc0ffc0ffffffffc0c0c0c0ffffffffffaaffaaffffffffff00ff00ffffffffffaaffaaffffffffaaaaaaaaffffffffffaaff00ffffffffffaaff00ffffffffffaaff00ffffffffaaaa0000ffffffffffaaaaaaffffffffffaaaaaaffffffffffaaaaaaffffffffff000000
  | 51 => 0xffffffffffffaaaaffffffffffff0000ffffffffffffaa00ffffffffffffaa00ffffffffffff8888ffffffffffff8888ffffffffffff5555ffffffffffff5555ffffffffffff00ffffffffffffff00ffffffffffffff0000ffffffffffff0000fffffffffff0ff00fffffffff0f00000fffffffffff0f0f0fffffffffff0f0f0
  | 52 => 0xffffffffffffffff8080808080808080ffffffffffffffff5555555555555555ffffffffffffffff0000000000000000ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffff0000ffffffffffffcc00ffffffffffffcc00ffffffffffffc0c0ffffffffffffc0c0ffffffffffffaaaaffffffffffffaaaa
  | 53 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffccccccccccccccccffffffffffffffffcccccccccc000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffc000c000c000c000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaa000000
  | 54 => 0xffffffffffffffffffffffffff000000ffffffffffffffffffffffffc000c000ffffffffffffffffffffffffaaaa0000ffffffffffffffffffffffff80808080ffffffffffffffffffffffff00000000ffffffffffffffffffffc000ffffc000ffffffffffffffffffff0000ffff0000ffffffffffffffffff00ff00ff000000
  | 55 => 0xffffffffffffffffffffffffffff0000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x38000001f00000000000000000000001fe00000000001ffe0000000b40000036800000000000000000000030e600000000007ce800000370000056e00000000000000000000007ef8000000007bdef00000007fffffffffffffffffffc0000000000003fffffffffffff
  | 1 => 0x3ffc0000000000000000000000000007ffffe000000000000040001e3e0007ffffffffffffffff00000003f00ff0000007ffffffe00000ff000007ffffffffffffff8000000007fff8000000007fffe000007f800000000000000000000000000003fffc0000000000000
  | 2 => 0x8001df9c000eff3ffffffffffffe000000f8ffe3e000000f8fffe3c000abfe00055fffffffffffffff000000645ffff000000645ffffe0003f7f0001f9ffffffffffffff8000000ff9fff8000000ff83fff00007ff80003fffffffffffffffc0000000fffffc0000000ffffff
  | 3 => 0x8001ffac000fef5ffffffffffffe000000ffffe4e000000ffe1fe5c000ffbe0007f57fffffffffffff0000007fff0ff0000007ff084fe0007fff0003ffffffffffffffff8000003ffffff8000003fffffff0003fe40001ffffffffffffffffc000001fffc080000001fffffff
  | 4 => 0x803e007c0ff01ffffffffffffffe0003ff00001fe007fff001ffffc000fffe0007ffffffffffffffff0000007ffffff0000007ffffffc0007fe00003ffc00000000000000000003ffff800000003fffff800003f9b8001feb70000000000000000001ffc3f7c000001fffdef7
  | 5 => 0x81fe037c0ff00afffffffffffffe007fff001e1fe007fff000109fc0e8019007f80fffffffffffffff003e60000f020003fff800ffffe07380e7039c07cfffffffffffff801f0fc007f8f801f0fc007ff8f01fc03f80fe00ffffffffffffffc003ffe000fffc003ffe0001fff
  | 6 => 0x2e00dc0000000000000000000000033f0001fbe00000000000000000004000000a800000000000000000000000f00000000000f7b0000a0014005004280000000000000000cc000006c0000cc0007806903b407681da036dffffffffffffc00f9e6003fce400f9e6003e1cd
  | 7 => 0x1000200080018000000000000000060000018000006000001f000005a00b402d00368000000000000000de600030e6000de600007ce800c0018006000300000000000000000f000000700000f000000070005c01b802e02b7000000000000000067e0003f7c00067e003def7
  | 8 => 0x1ee03dc0f701fb8000000000000007f3f001ffbe007f3f001fffb80e001c007000f80000000000000003e00000ff00003e00000fff0007000e000000000000000000000001f000007f8000000000000000027004e0138031c000000000000000c7e000303e000c7e0003e03c
  | 9 => 0x1fe03800ff01f00000000000000007fff001fe00007fff001ffe000ff01c007f80000000000000000003fff800ff00003fff8000000007f803703fc056e000000000000001fffc0007ef801fffc007bdee03fc01b81fe0000000000000000000fffe0003f7c00fffe0000000
  | 10 => 0x8e3e3ffc71f1fffffffffffffffe0f83ff07ffffe0f83ff07fffffc71f1e3e38f8f07fffffffffffff07c1ff83f00ff07c1ff83f000fe07f80ff03fc07ffffffffffffff801fffc007fff801fffc007fffe03fc07f80000000000000000000000fffe003fffc0000000000000
  | 11 => 0xb6c6cffdb6367ffffffffffffffe739c0f387fffe739c0f387ffffdb6366c6db1b338fffffffffffff39ce079c33f0739ce079c307f0e3ff8fdf1ffc7abfffffffffffff83ffffc1ff87f83ffffc1f8427f1c7ffef8e3ffd5fffffffffffffc1f07fffffc3fc1f07ffffc213f
  | 12 => 0xbefefdfdf7f7e7fffffffffffffe7f9fff3fe7ffe7f9fff3fe0fffdf6b7ed6fb5bf3afffffffffffff3fce679ff3f273fce679ff07f2edb1ffeb6d8ffbd7ffffffffffff9ce703fffff939ce703fff87f976d8dfbfb6c6fcffffffffffffffce7381e7fcfffce7381e7fc1fff
  | 13 => 0x4939327249c998e00000000000018c63f0c7981f18c63f0c79f01e0017006e00b80adc00000000000000019f8000fdf00019f800f7bdc0038027001c054e00000000000000000fc00078f80000fc007bd8e005c01b802e0237000000000000000067e0003f7c00067e003c0f7
  | 14 => 0xdbdb57b6dedabb6fffffffffffff9cfcf3c8bfe739cfcf3c8bf0e6edbfab7f6dfd5cffffffffffffffce73ffe45cfffce73ffe45f83ff6d2dfbfb696fe7fffffffffffffe7390cf3fe7ffe7390cf3ffc1ffb696ad2db4b5725fffffffffffff39c8679173c6739c867917e0c5
  | 15 => 0xffcfdf9ffe7eff3ffffffffffffffffc3ff8ffe3ffffc3ff8fffe3bfe7efce00000000000000000000fffe1ffc7ff1f00000000000001c7070e0e38387c00000000000007c1f003e07f807c1f003e07ff81befefdfdf7f7f3ffffffffffffff3fcfff9ff3fff3fcfff9ffe0ff
  | 16 => 0xffd1ff23fe8fea47fffffffffffffffcc0fffe041fffcc0ffe1084249c993924e4c470000000000000c631f863cc0f8c631f863c080f09242a5a492151b400000000000018c6300dd187318c6300dd03e75ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 17 => 0x71efc35f8f7e0ab8000000000001f07f3ff81e1bff07f3ff80109bffffffbffffff57fffffffffffffffffffffff0fffffffffff084ffff47fdfffa3fabfffffffffffffffff303fff87fffff303ff8427fffa3fffffd1ffffffffffffffffffff981ffffffffff981fffffff
  | 18 => 0x4919323248c998600000000000018c60f0c7980718c60f0c79f0067febffd7ff5ff7affffffffffffffffe67fffff27fffe67fff0ff2dc7070e0e38383c00000000000007c1f003e07f807c1f003e007f81fffffeffffffd5fffffffffffffffffffffffc3ffffffffffc213f
  | 19 => 0x7fefffdfff7fffbffffffffffffffffe7ffffff3ffffe7fffffff3fffffffffffffefffffffffffffffffffffffffffffffffffffc3ffffb7ff6ffdbff6dffffffffffffffff9e7ffffce7fff9e7fffe1cd
  | 20 => 0x2400000120040000000000000000030c000000000030c0000f000000000000000200000000000000000000000000000000000007800000000000000100000000000000000000000000000000000003c00004000800200010000000000000000060000003000006000000030
  | 21 => 0x10000000000000000000000000000000000001e000471f1e3e38f8f27fffffffffffff07c1ff83f00ff07c1ff83f078fc0090012004801240000000000000000c300000630000c300003c64004800000240000000000000000000061800000000006180000000
  | 22 => 0x14002800a0085000000000000000019800000d8000198000f00d0000000000000400000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000
  | 23 => 0x2000c0010000800000000000000003000001f8000030000000180000004000000a800000000000000000000000f00000000000f7b00000002000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000
  | 24 => 0xe009c0070153800000000000000003f0001e3e00003f001ef638017002e00b8005c00000000000000019f80000df00019f800000dc00000000000000000000000000000000000000000000000000000000000100000000000000000000000000000003c000000000000000
  | 25 => 0x80000000000000000000000000000001e00000000000000000000040000000000000000000000000000000f0000000000000000000000000000400000000000000000000000000000000000078000004000800200010000000000000000060000003000006000000030
  | 26 => 0x2e00400170008000000000000000033f000018000033f00000180017002e00b8005c00000000000000019f80000df00019f800000dc00b8000005c00000000000000000000cfc0000000000cfc00000000000010000002a000000000000000000000003c00000000003dec0
  | 27 => 0x2e00800000000000000000000000033f0001e0000000000000000017000000b8000000000000000000019f800000000019f8000000000b8000005c00000000000000000000cfc0000000000cfc0000000005c000002e0200000000000000000067e000000000067e003c000
  | 28 => 0x2e00800170000000000000000000033f0001e0000033f00000000017000000b8000000000000000000019f800000000019f8000000000b8020005c05400000000000000000cfc0007800000cfc007bd80005c010002e0000000000000000000067e0003c0000067e0000000
  | 29 => 0x2e00dc0170000000000000000000033f0001fbe00033f00000000017006e00b8000000000000000000019f8000fdf00019f8000000000b8037000000000000000000000000cfc0007ef80000000000000005c010002e02a0000000000000000067e0003c0000067e003dec0
  | 30 => 0x8e3e3c7c71f1e0fffffffffffffe0f83ff07e01fe0f83ff07e001f87001e003800f00000000000000007c00003f000007c00003f0000000b8037005c056e0000000000000000cfc0007ef8000cfc007bdee005c01b802e0000000000000000000067e0003f7c00067e0000000
  | 31 => 0x5b6366c6db1b338fffffffffffff39ce079c33f0739ce079c307f0e38f8f3f1c7c7d7fffffffffffff83e0ffc1f87ff83e0ffc1ffbdff1c7c79f8e3e3c1fffffffffffffc1f07fe0fc3ffc1f07fe0fc003f
  | 32 => 0x20000001000000000000000000000007000000000000700000001010200080804000000000000000018003800c0000180038000c000008000000400000000000000000000001c000000000001c00000004000800200010000000000000000060000003000006000000030
  | 33 => 0x302060018100c00000000000000003c007001c00003c0070001c0018100000c080000000000000000001e003800000001e00380000000c0000006000000000000000000000f000000000000f000000000006000800300010000000000000000078000003000007800000030
  | 34 => 0x200080010004000000000000000060000030000006000003000000001a103400d082680000000000000001e603800e60001e6038078e800d0012006801240000000000000000f300000630000f300003c651c7c78f8e3e3c1fffffffffffffc1f07fe0fc03fc1f07fe0fc003f
  | 35 => 0x2400a8012005400000000000000063000037400006300003740000105240a482920348000000000000300d8618030c6300d8618007cc89242a484921519000000000000018c6300dd181018c6300dd03e104101020208080c00000000000000c03000600c000c030006001f00
  | 36 => 0x2480a9012405460000000000000063180037460006318003740f80121254249092a2480000000000003181861ba00c63181861ba078c89002a004801510000000000000018c0000dd000018c0000dd03c00486950d2434a81a0000000000000c607986e80398c607986e8003a
  | 37 => 0x24b4000125a00000000000000000631bcc0000000631bcc0000000125a000092d00200000000000000318de60000000318de60000780092d00104968002000000000000018c6f3000006018c6f300000060496952424b4a8480000000000000c637986e8c080c637986e80108
  | 38 => 0x24b4800125a40000000000000000631bcc3000000631bcc3000000125a100092d08000000000000000318de60380000318de60380000092d00004968000000000000000018c6f3000000018c6f300000000496800924b400920000000000000c637980000318c637980001e32
  | 39 => 0x24b4a96800000000000000000000631bcc37461cc0000000000000125a540092d2a000000000000000318de61ba0000318de61ba0000092d20524969018000000000000018c6f30c0186318c6f30c003e00496902024b480c00000000000000c63798600c000c637986001f00
  | 40 => 0xffd1ff23fe8fee47fffffffffffffffcc0fffe041fffcc0ffe1f847ff8ffb1ffc7f563ffffffffffffffffe07fff0e0ffffe07ff084e092d2a5a496951b400000000000018c6f30dd187318c6f30dd03e74496952d003020180000000000000c637986e8c3980007800e00038
  | 41 => 0x2e00dc0000000000000000000000033f0001fbe00000000000000000004000000a800000000000000000000000f00000000000f7b00000002000000000000000000000000000000078000000000000000005040a0028221400000000000000006600e003600006600e3c034
  | 42 => 0x302060018100c00000000000000003c007001c00003c0070001c000010000000800000000000000000000003800000000000380000000c0838006045700000000000000000f001c07f00000f001c7bdf0005c01b802e02b7000000000000000067e0003f7c00067e003def7
  | 43 => 0x20a88151054416a0000000000000601b3030061b0601b30301ef9a001f107e00f88afc0000000000000001ff8380fff0001ff838f7bfc00f883f006040300000000000000000ffc1c07ff8000f001c00070007c01b803e02b700000000000000007fe0003f7c0007fe003def7
  | 44 => 0x20808181040417000000000000006018003007e00601800301efe01040408082020300000000000000300c001803000300c0018007c008002020400100000000000000001800000c007801800000c000000485150a2428aa140000000000000c606606e80360c606606ebc034
  | 45 => 0x24be81dd25f417b8000000000000631bff3007fbe631bff301effb9217546e9002a00000000000000031819f9ba0fdf3180001ba0000092d2a5a496951b400000000000018c6f30dd187318c6f30dd03e7448015102400aaa00000000000000c600006e83c00c600006ebdec0
  | 46 => 0x24bea9fd25f557f8000000000000631bff3747ffe631bff375efff925f54b492faa368000000000000318dff9ba30e6318dff9ba07ce892faa374969500000000000000018c6ffcdd07ef98c6f30dd00000497d52d24bea8da0000000000000c637fe6e8c398c637fe6e81f3a
  | 47 => 0x4101020208081800000000000001806000c018001806000c01f0002080800104040000000000000000c030006000000c030006000000104000008200040000000000000060180000000006018000007800080020004001020000000000000030000018000003000001803c000
  | 48 => 0x49113222488988400000000000018c60c0c7980418c60c0c781004240098012004c000000000000000c6000063c0000c6000063c00001200400090020000000000000000630000300000063000030000000825204a41290314000000000000300c661803036300c661803e034
  | 49 => 0x48013002400980000000000000018c0000c7800018c0000c7800002414982920a4c850000000000000c6019863c00d8c6019863cf00d120a4c14900260000000000000006300cc31e006c63000031e0000090426084821301000000000000031806018f003031806018f00030
  | 50 => 0x4938000249c000000000000000018c63f000000018c63f00000000249499292404cc00000000000000c6319863cc0d8c6300063cf80012404c809202660000000000000063180031e600063180031e7c000920264048013000000000000000318c0018f300031800018f00000
  | 51 => 0x4938005249c010a00000000000018c63f000001b18c63f0001e01a249c002924e00000000000000000c631f800000d8c631f80000000124e0000927000000000000000006318fc00000006318fc00000000927060e4938301c000000000000318c7e00f003e318c7e00f0003c
  | 52 => 0x4939020249c818000000000000018c63f0c0180018c63f0c01f000249c810124e40c00000000000000c631f8600c000c631f8600f800124e4080927000000000000000006318fc30060006318fc00000000927200049390000000000000000318c7e1800000318c7e18000000
  | 53 => 0x49393270000000000000000000018c63f0c7981f00000000000000249c990124e4cc00000000000000c631f863cc000c631f863cf800124e4c00927260000000000000006318fc31e00006318fc31e00000927204a49390300000000000000318c7e1803036318c7e1803e000
  | 54 => 0x4125024a09281c9000000000000180630cc01818d80630cc01ff197fe8ff91ff47f523fffffffffffffffe607fff020fffe607ff0842338fcf1f9c7e783fffffffffffffe3e0fff1f807fe3e0fff1f8007e927264e4939331c000000000000318c7e18f303e318c7e18f3e03c
  | 55 => 0x4939020249c818000000000000018c63f0c0180018c63f0c01f0002400800120040000000000000000c600006000000c600006000000104bc0b7825e076e0000000000006018cff0067efe018cff007fdee820204041010300000000000000300c001803000300c001803e000
  | 56 => 0x493f02de49f81db80000000000018c63ffc019fbf8c63ffc01ff7ba49f800124fc0000000000000000c631ffe000000c631ffe000000124bccb7925e676e0000000000006318cff1e67efe318cff1e7fdee9202650490133a0000000000000318c0018f33c0318c0018f3fec0
  | 57 => 0x6dbdbb7800000000000000000001ef7bfcf7de1fc00000000000003280d5019406ac00000000000000f1b0007bac000f1b0007baf800124fccbf000000000000000000006318fff1e67ff80000000000000927e64e493f331c000000000000318c7ff8f303e318c7ff8f3e03c
  | 58 => 0x7001c003800e1000000000000001f00000f800001f00000f81e00038e0e181c7070500000000000000f83e007c0f000f83e007c008401c007000e00380000000000000007c00003e000007c00003e000000db7b76f6dbdbbde0000000000003def7f9efbc3fbdef7f9efbff3e
  | 59 => 0x7001c003800e0000000000000001f00000f800001f00000f8000003800e041c0070a80000000000000f800007c00f00f800007c0f7b01c007020e00380000000000000007c00003e007807c00003e000000e003810000000000000000000003e00001f003c000000000000000
  | 60 => 0x71c0008000000000000000000001f07c000001e00000000000000038e00001c7000000000000000000f83e000000000f83e0000000001c700000e38004000000000000007c1f0000000007c1f0000078000e38386071c1c1400000000000003e0f801f03c003e0f801f002100
  | 61 => 0x71c000838e000000000000000001f07c000001e01f07c00000000038e00001c7000000000000000000f83e000000000f83e0000000001c700020e38005400000000000007c1f0000007807c1f000007bd80e38001071c000000000000000003e0f8000003c03e0f8000000000
  | 62 => 0x71c1c38000000000000000000001f07c00f81fe00000000000000038e0e041c7070000000000000000f83e007c00f00f83e007c000001c707000e38380000000000000007c1f003e000007c1f003e000000e38200071c100000000000000003e0f8018000003e0f8018000000
  | 63 => 0x71c1c3838e0e1f00000000000001f07c00f81fe01f07c00f81ffe038e0e1c1c7070000000000000000f83e007c0ff00f83e007c000001c7070e0e38000000000000000007c1f003e07f807c1f0000000000e38387071c000000000000000003e0f801f03fc03e0f8000000000
  | 64 => 0x71e1c3c001000080000000000001f07f00f81ff8000030000000187fe8ffd1ff47ffa3fffffffffffffffe607ffff20fffe607fffff23ff47fe8ffa3fa91ffffffffffffffff303ffff907fff303ff84211ffa3fe47fd1fd48ffffffffffffffff981fffc083fff981ffc2108
  | 65 => 0x702fc0df800e0000000000000001f0033ff801fbff00000f80000038f4e1e9c7a70fd0000000000000f83f987c0ffd8f83f987c0fffd1c0a7014e05384280000000000007c00cc3e0006c7c00cc3e078068e38387071c1c3e00000000000003e0f801f03fc03e0f801f03ffc0
  | 66 => 0x71efc0df8e0e0000000000000001f07f3ff801fbff07c00f80000038f7e001c7bf0000000000000000f83f9ffc00000f83f9ffc000001c7070e0e38387c00000000000007c1f003e07f807c1f003e07ff80e383870000000000000000000003e0f801f03fc000000000000000
  | 67 => 0x71f1e3e0018100c0000000000001f07fc0ff1ffc00003c0070001c3818f031c0c78060000000000000f801e07f800e0f801e07f8000e1c7bf0f7e3df87ee0000000000007c1fcffe07feffc1fcffe07ffeee3df870002e00000000000000003e0fe7ff03fc0000067e0000000
  | 68 => 0x79c1f38240098000000000000001fc7c00ff9fe018c0000c7800003afaf5c092d2a000000000000000f9bfe67faff00318de61ba00001d707ae0480150000000000000007cdf003fd7f8018c0000dd00000e3e3c7c71f1e3f80000000000003e0ff81fe3ff83e0ff81fe3fff8
  | 69 => 0x7e01c003f0000000000000000001ff8000f800001ff800000000003f000001f8000000000000000000ffc0000000000ffc00000000001f800000fc0000000000000000007fe00000000007fe00000000000fc000007e0000000000000000003ff00000000003ff00000000000
  | 70 => 0xff7ffefffbfff9ffffffffffffffffe7fffff9fffffe7ffffff07fff1ffe3ff8fff07fffffffffffffffc1fffff00ffffc1fffff000fdf807f00fc03f8000000000000007fe0003ff80007fe0003ff80000fc038007e0000000000000000003ff0001f000003ff00000000000
  | 71 => 0xffdbffb7fedffb6ffffffffffffffffcf3ffffe73fffcf3ffff0e6ffffffbffffff57fffffffffffffffffffffff0fffffffffff084ffff47fc8ffa3fa91ffffffffffffffff303fff8107fff303ff84211ff9fff3ffcfffe7ffffffffffffffff87fffffc7ffff87ffffffc7
  | 72 => 0x7e01fc03f00ff000000000000001ff8000ffe0001ff8000fffe0003f12fe25f897f248000000000000ffc1867ff00c6ffc1867ff078c9f887f10fc43f8200000000000007fe0c03ff80607fe0c03ff80060fc03f807e01fc000000000000003ff0001ffc0003ff0001ffc0000
  | 73 => 0x7e01fc83f00fe000000000000001ff8000ffe1e01ff8000ffe00003f00fe4000000000000000000000ffc0007ff0f0000000000000001f800000fc0000000000000000007fe00000000007fe00000000000fc53f8a7e29fe140000000000003ff0661ffc0363ff0661fffc034
  | 74 => 0x7e2fc083f00e0000000000000001ff833ff801e01ff8000f8000003f170001f8b80000000000000000ffc19f8000000ffc19f80000001f807f20fc03fd400000000000007fe0003ff87807fe0003fffbd80fc03f907e0000000000000000003ff0001ffc3c03ff00000000000
  | 75 => 0x7e2ffc83f17fe000000000000001ff833fffe1e01ff833fffe00003f17fe01f8bff000000000000000ffc19ffff0000ffc19ffff00001f8bf020fc5f85400000000000007fe0cffe007807fe0cffe07bd80fc5f8107e2e00000000000000003ff067ff003c03ff067e0000000
  | 76 => 0xfe3ffcfff1ffe0ffffffffffffffff83ffffe1fffff83ffffe001fbf17fe6ff8bffadc000000000000ffc19ffff0fdfffc19fffff7bddf8bff37fc03f8000000000000007fe0cffff87efffe0003ff80000fc5ff907e2ffea00000000000003ff067fffc3c03ff067ffffdec0
  | 77 => 0x7ea5fd4bf52fe690000000000001ff9b0cffe618dff9b0cffe0f993f40fe81fa07f300000000000000ffcc007ff3000ffcc007ff07c01f8c7f18fc63f8300000000000007fe0f03ff80707fe0f03ff80070fc03f807e01fc000000000000003ff0001ffc0003ff0001ffc0000
  | 78 => 0x7f39fc53f9cff0a0000000000001ffe3f0ffe01b1ffe3f0fffe01a3f80ff01fc07fc00000000000000fff0007ffc000fff0007fff8001f8fff3ffc63f8300000000000007fe0fffff87ffffe0f03ff80070fd6bfa07eb5fcc00000000000003ff3799ffcc003ff3799ffc1f00
  | 79 => 0x7fc00083f0000000000000000001fffc000001e01ff800000000003fe00001ff000000000000000000fffe000000000fffe0000000001ff00000fc0000000000000000007fff0000000007fe00000000000fe73fc07f39ff000000000000003ffc7e1fff0003ffc7e1fffe000
  | 80 => 0x7fc1c383fe0e1f00000000000001fffc00f81fe01fffc00f81ffe03fe0e1c1ff070f80000000000000fffe007c0ff00fffe007c0fff01ff00020ff8005400000000000007fff0000007807fff000007bd80ff800107fc000000000000000003fff8000003c03fff8000000000
  | 81 => 0x7fc1fc03fe0fe000000000000001fffc00ffe0001fffc00ffe00003fe0fe41ff07fa80000000000000fffe007ff0f00fffe007fff7b01ff07f20ff83f8000000000000007fff003ff87807fff003ff80000ff83fe07fc1fd400000000000003fff801fffc003fff801ffc2100
  | 82 => 0x7fc1ff83fe0fff00000000000001fffc00ffffe01fffc00fffffe03fe0ffc1ff000000000000000000fffe007ffff00fffe0000000001ff07fe0ff8000000000000000007fff003ffff807fff0000000000ff83ff07e01fc000000000000003fff801ffffc03ff0001ffc0000
  | 83 => 0x7fefffdffe0fff00000000000001ffff3ffffffbffffc00fffffe03ff7ffeff8bffadc000000000000ffff9ffffffdfffc19fffff7bddffb8000fc5c00000000000000007fffcfc0000007fe0cfc0000001ffa3ff47fd1fd48ffffffffffffffff981ffffc83fff981ffc2108
  | 84 => 0x7ffe00dffff015b8000000000001ffffff0001fbfffffff001ef7bffff01bffff8057fffffffffffffffffff800f0ffffffff800084fdfff8000fffc00000000000000007fffffc0000007fffffc0000000ffe3ffc7e31fc180000000000003ffff81fffff83ff0781ffc0038
  | 85 => 0x7ffe0383fff01f00000000000001ffffff001fe01ffffff001ffe03fff0139fff80c70000000000000ffffff800c0f8ffffff800f80f1fff805afffc01b40000000000007fffffc0018737fffffc0003e74fffc00c7ffe00180000000000003fffffe0000383fffffe0000038
  | 86 => 0xffffdf9ffffeff3ffffffffffffffffffff8ffe3ffffffff8fffe3ffffbf7ffffdfcffffffffffffffffffffe7fcfffffffffe7ff83fffff8f1ffffc783fffffffffffffffffffc1f807fffffffc1f8007efffc07ffffe00000000000000003fffffe003fffffffffe0000000
  | 87 => 0x7ffe0003fff00000000000000001ffffff0000001ffffff00000007fffffd7fffff7affffffffffffffffffffffff27fffffffff0ff2ffffffdffffffabfffffffffffffffffffffff87ffffffffff8427ffffffe47ffffd48ffffffffffffffffffffffc083ffffffffc2108
  | 88 => 0x7ffe004bfff00490000000000001ffffff000018dffffff0000f193fff0001fff80000000000000000ffffff8000000ffffff80000001fff8000fffc01000000000000007fffffc0000007fffffc0003c00fffc0087ffe00100000000000003fffffe0000303fffffe0000030
  | 89 => 0x7ffe008000000000000000000001ffffff0001e0000000000000003fff0001fff80000000000000000ffffff8000000ffffff80000001fff8014fffc04280000000000007fffffc00006c7fffffc0078068fffc0007ffe02000000000000003fffffe0000003fffffe003c000
  | 90 => 0x7ffe005ffff000b8000000000001ffffff00001bfffffff000001bbfff0001fff80000000000000000ffffff8000000ffffff80000001fff8020fffc05400000000000007fffffc0007807fffffc007bd80fffc0107ffe00000000000000003fffffe0003c03fffffe0000000
  | 91 => 0x7ffe0083fff01500000000000001ffffff0001e01ffffff001ef603fff0041fff80000000000000000ffffff8000f00ffffff80000001fff8020fffc00000000000000007fffffc0007807fffffc0000000fffc0087ffe00100000000000003fffffe0000303fffffe0000030
  | 92 => 0x7ffe00dffff00000000000000001ffffff0001fbfffffff00000003fff006ffff80000000000000000ffffff8000fdfffffff80000001fff8037fc0000000000000000007fffffc0007efffe00000000000fffc01b800000000000000000003fffffe0003f7c0000000000000
  | 93 => 0x7ffe0043fff00080000000000001ffffff0000181ffffff00000183fff0001fff80000000000000000ffffff8000000ffffff80000003fff8f3ffffc783fffffffffffffffffffc1f87ffffffffc1f8007efffc01bfffe02b70000000000003fffffe0003f7ffffffe003def7
  | 94 => 0x7ffe814bfff40690000000000001ffffff300618dffffff3000f993fff4081fffa0300000000000000ffffff9803000ffffff98007c01fffa000fffd00000000000000007fffffcc000007fffffcc000000fffc40c7ffe20180000000000003fffffe0e00383fffffe0e00038
  | 95 => 0x7ffea8dffff54000000000000001ffffff3741fbfffffff37400003fff107ffff88060000000000000ffffff8380fffffffff838000e1fffaa12fffd51240000000000007fffffcdd00637fffffcdd03c64fffd5007ffea8000000000000003fffffe6e80003fffffe6e80000
  | 96 => 0x7fff3203fff99800000000000001ffffffc798001ffffffc79f0003fff9801fffcc000000000000000ffffffe3c0000ffffffe3c00001fffc094fffe06280000000000007ffffff00606c7ffffff007c068fffe0407fff03000000000000003ffffff8030003ffffff803e000
  | 97 => 0x7fffc303fffe0a00000000000001fffffff81e001fffffff8010803fffe001ffff0000000000000000fffffffc00000fffffffc000001ffff000000000000000000000007ffffffe0000000000000000000fffe64e7fff331c0000000000003ffffff8f303e3ffffff8f3e03c
  | 98 => 0x7fffc383fff00000000000000001fffffff81fe01ffffff00000003fffe001ffff0000000000000000fffffffc00000fffffffc000001ffff020ffff85400000000000007ffffffe007807ffffffe07bd80ffff8107fffc0000000000000003fffffff003c03fffffff000000
  | 99 => 0x7fffc0dc00000000000000000001fffffff801fbe00000000000007fffffd1fffff523fffffffffffffffffffffff20fffffffff08421ffff0e0ffff87c00000000000007ffffffe07f807ffffffe07ff80ffff8707fffc0000000000000003fffffff03fc03fffffff000000
  | 100 => 0x7fffc383fffe1f00000000000001fffffff81fe01fffffff81ffe03fffe1c1fff80000000000000000fffffffc0ff00ffffff80000001ffff037ffff856e0000000000007ffffffe007effffffffe07bdeeffff81bffffc0000000000000003fffffff003f7ffffffff000000
  | 101 => 0x7fffe96bffff46d0000000000001ffffffff461cdffffffff40f9d3ffff1f1fff88060000000000000ffffffff8ffe0ffffff838000e1ffff0f7ffff87c00000000000007ffffffe07feffffffffe07ff80ffff87bfffe02b70000000000003fffffff03ff7ffffffe003def7
  | 102 => 0xfffffc7fffffe0ffffffffffffffffffffffe01ffffffffffe001fbffffe01fffff000000000000000fffffffff0000fffffffff00001ffffce0fffe60000000000000007fffffffe7f807ffffff1e00000ffffe4e7ffff31c0000000000003ffffffff303e3ffffffff3e03c
  | 103 => 0x7ffffcdfffffe000000000000001ffffffffe1fbfffffffffe00003ffffe41fffffa80000000000000fffffffff0f00ffffffffff7b01fffff12fffff9240000000000007ffffffff80637ffffffff83c65fffffe47ffffd48ffffffffffffffffffffffc083ffffffffc2108
  | 104 => 0x7fffff83ffffe000000000000001ffffffffffe01ffffffffe00003ffffe81fffff300000000000000fffffffff3000fffffffff07c01fffff18fffff8300000000000007ffffffff80707ffffffff80070fffff9bfffffeb70000000000003ffffffffc3f7ffffffffffdef7
  | 105 => 0x7ffffffc01000080000000000001ffffffffffffe00030000000187fffffffff47f523ffffffffffffffffffffffffffffe607ff08421fffffff000000000000000000007ffffffffffff80000000000000ffffff07fffffe00000000000003ffffffffffc03fffffffffffc0
  | 106 => 0x7ffffffc00000000000000000001ffffffffffffe00000000000003ffffffe00b80adc000000000000fffffffffffff00019f800f7bddfffffff005c00000000000000007ffffffffffff8000cfc0000000fffffff802e00000000000000003ffffffffffffc00067e0000000
  | 107 => 0x7ffffffe49c998e0000000000001fffffffffffff8c63f0c79f01e3ffffffe92d2a368000000000000fffffffffffff318de61ba07ce9fffffff496900000000000000007ffffffffffff98c6f30c000000fffffff803020180000000000003ffffffffffffc0007800e00038
  | 108 => 0x7ffffffffff00000000000000001fffffffffffffffffff00000003ffffffff807f000000000000000fffffffffffffffc0007ff00001ffffffffc03f8000000000000007ffffffffffffffe0003ff80000ffffffff1c1c0000000000000003fffffffffffffe0f801f000000
  | 109 => 0x7ffffffffffe0000000000000001ffffffffffffffffffff8000003ffffffffff80000000000000000fffffffffffffffffff80000001ffffffffffc00000000000000007ffffffffffffffffffc0000000ffffffffffe00100000000000003ffffffffffffffffffe0000030
  | 110 => 0xffffffffffffc000000000000003fffffffffffffffffffffc0000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x1e000006000000001e6d4000000001398c000000000000000000000d000003000000000b1620000000001cc6000000000000000000000580000100000000029a50000000004a4200000000000000000000003fffffc0000000000003ffffffffdefff
  | 1 => 0x1fe00000000000001fe7fe000000001080000000000000000000000f00003ff00000000f00950000007df39dfc00000000000000000000780000180000000079b50000000004e630000000000000000000003c000000000000003cda80000000021000
  | 2 => 0xee60003b800000058eae3e00000058f4a23800000000000000000055f000157000000245f77b000000245bcd740000000000000000001f880007e0000000678acb800000067828ce00000000000000000003fc0000fc00000003fcffc00000003e733f
  | 3 => 0x166a00059a000000ba76a4e000000ba61aa580000000000000000008f400023d00000051fa0b500000051f084bc00000000000000000040780010180000028879b50000002884e6300000000000000000002010000ffc0000014428080000001f7ce77f
  | 4 => 0xf8060000000000000007d55000b5cc0000000000000000000fff0003ff0000007dff7ff0000007dfbddfc0000000000000000007ff8001ff8000003effbff8000003efdeefe0000000000000000003fec000ff8000001f7d5f7c000001f7ed677
  | 5 => 0x10008004002005040001404000504000010840000000000000000008004007c03002820000a020003eaa8005ae60000000000000000003801800e00000b054002d85000b0540063100000000000000000000c00400300000180a000640800180a0001880
  | 6 => 0x2e016000000002d15000b6940000000010800000000000000000001700b005c0200168a8005b4a00168a800d6a4000000000000000000a005002801000844000212400084400068420000000000000000003401800d00400e8a2003a8a000e8a20032188
  | 7 => 0x3801c00e006007150001c4d0007150001b18c000000000000000001a00d006803002ca2000b162002ca20001ec6000000000000000000c00600300180145000050300014500000c630000000000000000005c02c017008005a2a0016d28005a2a0035a90
  | 8 => 0x3e01e00f806007d55001f6d4007d55001bdcc000000000000000001f00f007c03003eaa800fb6a003eaa800dee6000000000000000000f807800000001f554007db500000000042000000000000000000007003801c00c00e2a000389a000e2a00036318
  | 9 => 0x3e01e00f806007d55001f6d4007d55001bdcc000000000000000001f00f007c00003eaa800fb6a003eaa800c620000000000000000000f805803e01001f554002da5001f554006b520000000000000000007c02c01f00000faaa0016d2800faaa0031880
  | 10 => 0x7c01fe1f007e0f82aa05fe7fe0f82aa05f399f80000000000000003e00f00f803c07c15502f009507c15502f0009c00000000000000000f807803e01801f554007db5001f554006f730000000000000000007c03c00000000faaa003eda80000000021000
  | 11 => 0x18c667e63199e318c0f187fede318c0f1873fed8000000000000000c63331318ccc18c6078c31d0718c6078c30730c0000000000000001f407a07d01e83f4ba817d05a83f4ba8178425e0000000000000000f823d03e08f41f05554fe82d41f05554fc212f
  | 12 => 0x1fc67e27f19f83f8eaf1de3b2e3f8eaf1de0e738000000000000000d63331358ccc1dc6478e31d071dc6478e30730c000000000000000631d9a98c7668c6303ee9de938c6303ee987b96000000000000000318cfc4c633f063181e33c765c63181e33c1ce7
  | 13 => 0x27089849c22608e22b045885308e22b0459c0120000000000000001ee77f37b9dfc5ad71facf5f9f5ad71facfe739c000000000000000e73bb9b9ceee2d6b0fd63af8fad6b0fd63f398e0000000000000005b957c96e55f12b4c7693d3a752b4c7693f80e7
  | 14 => 0x295aaaca56aaa94f47348bdc7294f47348bd0e680000000000000014a55525295544a5219a454e194a5219a45e0314000000000000000a52af9294abe25290cd27a74ea5290cd27f01ce00000000000000052955494a5551294866915386529486691780c5
  | 15 => 0x39ceee6e73bb8b5ac3f58ebe3eb5ac3f58fce638000000000000001ce77730000005ad61fac75f1f00000000084000000000000000000e03b81b80ee02c0b055602f852c0b05560739800000000000000005f957c97e55f13f4d769bd3a753f4d769bf80e7
  | 16 => 0x42110090844034a50c0a6140414a50c0a60108400000000000000023888c48e2231a7297053ca0b0a7297053c084b0000000000000001084406c21101d2943029858b15294302980e6300000000000000007f9dfcdfe77f17f5d7ebbd7e7d7f5d7ebbf9ce7
  | 17 => 0x45d11e917447b45d26aa3f416b45d26aa3e10978000000000000002108804842201a52860530a020a528605300842000000000000000108447a42111ed2943029fd05ad2943029f8425e000000000000000842203e10880e94a1814c3cdaa94a1814c27318
  | 18 => 0x631988d8c6623ce70f0e69c471ce70f0e69d0860000000000000002d6bb35b5aecdbdee67df3bd27bdee67df30f72c000000000000001605d82d81760dc17116e85e915c17116e807b900000000000000008fa23d23e88f69fa5d54fe82d69fa5d54fc212f
  | 19 => 0xfffffffffffffff8020010008004000100000008000010000021080000000000000003deff77f7bfddfffe7fff7ff3ffffe7fff7ef73c000000000000001bf6efb6fdbbef7fdbefbff75ef7fdbefbff43de000000000000000d6b755b5add57bde9e7dd7b8e7bde9e7dd7a1cd
  | 20 => 0xfffffffffffffff94a4412529104210b0c1002284210b0c1002f087ffffffffffffffca522a92948aa10858608a11c610858608a178cbffffffffffffffe40910490244108024104008a10802410400bc21fffffffffffffff084022021008800060002003000006000204230
  | 21 => 0xfffffffffffffffa02881480a2048021104008490802110401e1087ffffffffffffffcbf22f92fc8be17c5d70af11d717c5d70af178dfffffffffffffffe52915494a4550842c304508e30842c30450bc65fffffffffffffff2948a80a522a042161822802104216182280c22
  | 22 => 0xfffffffffffffffb800e00e00380b000005800800b0000058042207ffffffffffffffd2944ca4a513242119820c42d842119820cf08d3ffffffffffffffe94a2652528992108cc106216c2108cc10678469fffffffffffffff4a013012804c108044083002410804408308024
  | 23 => 0xfffffffffffffffbc2ef16108044b02f15590bf9400030001129187ffffffffffffffdc1770b705dc258168aac05f4a58168aac0f7b43ffffffffffffffee0bb858000002c0b455602fa500000000042001fffffffffffffff705dc01c17701605a2ab003001605a2ab018cc0
  | 24 => 0xfffffffffffffffbdcefe6f73bf8b5ae3f59ebf3eb5ae3f59fce73fffffffffffffffdee07f07b81fc5ac1152cf04955ac1152cf2119fffffffffffffffef703f83dc0fe2d608a967824aad608a967908cffffffffffffffff795deaca402a1625e3ab297f3842041022a1422
  | 25 => 0xfffffffffffffffbdeeff6f703f8b5af3f59ebfbeb5822a59f4a33fffffffffffffffdef77fb0000005ad79facf5fdf00000000084003ffffffffffffffef7a3fd3de8ff2d68ce967a36ead68ce967f8ceffffffffffffffff7bc1fe1ef07f96b0654b3c13556b0654b3cc677
  | 26 => 0xfffffffffffffffbdee110f7b844b5af3f0101180b5af3f010a5587ffffffffffffffdef70f07bdc3c5ad79f80f08955ad79f80f4229fffffffffffffffef7b8003dee002d6bcfc0004002d6bcfc0021101fffffffffffffff7bddfedef77f96b5e7eb3d7f7d6b5e7eb3fdef7
  | 27 => 0xfffffffffffffffbdeee16000000b5af3f580be9400000000108007ffffffffffffffdef77007bddc05ad79fac00c005ad79fac063303ffffffffffffffef7ba603dee982d6bcfd0604482d6bcfd0631149fffffffffffffff7bdd029ef74096b5e7e80129216b5e7e803ca90
  | 28 => 0xfffffffffffffffbdeeff6f7bbf8b5af3f59ebfbeb5af3f59fce73fffffffffffffffdef77f07bddfc5ad79facf0c955ad79facf6339fffffffffffffffef7bb85bdeee12d6bcfd602fa52d6bcfd607bda1fffffffffffffff7bddc2def70016b5e7eb017d296b5e7e0031880
  | 29 => 0xfffffffffffffffbdeeff6f7bb80b5af3f59ebfbeb5af3f581ce607ffffffffffffffdef77fb7bdc005ad79facf5fdf5ad79f800c6203ffffffffffffffef7bbfd8000002d6bcfd67afef80000000042001fffffffffffffff7bddfedef77f96b5e7eb3d7f7d6b5e7eb3fdef7
  | 30 => 0xfffffffffffffffbfc0fe0ff03f8bf82aa5de092abf82aa5de4233fffffffffffffffdfe07f07f81fc5fc1552ef04955fc1552ef2119fffffffffffffffef7bbfdbdeeff2d6bcfd67afefad6bcfd67fbdeffffffffffffffff7bddfedef77f16b5e7eb3d7f7d6b5e7eb3f9ce7
  | 31 => 0xfffffffffffffffc03101900c407405140a2140c1405140a20318c7ffffffffffffffdee37f17b8dfc5ac717acf1d975ac717acf2739fffffffffffffffeffbbfdbfeeff2febefd77afefafebefd77fbdeffffffffffffffff7fddfec3e00f17f5f7ebbd7f7c1f05540be1027
  | 32 => 0xfffffffffffffffc63111918c4474a53c0a7141c14a53c0a70319c7ffffffffffffffe3108888c4222a501c053800c0a501c0538108c3fffffffffffffff1804404601105280a029c00405280a029c00041fffffffffffffff886223221888e80a681462838280a6814606338
  | 33 => 0xfffffffffffffffc63111918c4474a53c0a7141c14a53c0a70319c7ffffffffffffffe3188808c6220a529e05380080a529e053800083fffffffffffffff18c406463101d294f029850305294f02980c631fffffffffffffff8c6022231808a94a7800a0030294a7800a04230
  | 34 => 0xfffffffffffffffd001401400501600000b200001600000b2002007ffffffffffffffeb5aaadad6aabb5ade65bab1e6b5ade65ba1fcebfffffffffffffff5ad556d6b555dad6f32dd58f35ad6f32dd0fe75fffffffffffffff8fe23f23f88fe9fa7d54fe83d69fa7d54fc633f
  | 35 => 0xfffffffffffffffd6815415a05516b0288b7401096b0288b7402117ffffffffffffffea5aaada96aabb0ada659ab1e6b0ada659a1fcebfffffffffffffff48d506d23541da96712d858b15a96712d80fe31fffffffffffffffa06a83681aa0ec0b289642c58ac0b2896407f18
  | 36 => 0xfffffffffffffffd6b555b5ad5576b5bccb7563cd6b5bccb743f9d7ffffffffffffffeb52aa9ad4aaab585c65ba11c6b585c65ba178cbfffffffffffffff5a9554d6a5555ac2e32dd08e35ac2e32dd0bc65fffffffffffffffad02a82b40aa2d605116e80212d605116e80422
  | 37 => 0xfffffffffffffffd6b45415ad1516b5bcc15401096b5bcc15406117ffffffffffffffeb5a209ad6882b5ade60a01142b5ade60a017843fffffffffffffff5ad04456b4115ad6f301400605ad6f301409461fffffffffffffffad6a012b5a806d6b7994c28082d6b7994c02908
  | 38 => 0xfffffffffffffffd6b54015ad5016b5bccb6000016b5bccb6006007ffffffffffffffeb5a880ad6a20b5ade65380080b5ade653802083fffffffffffffff5ad40656b501dad6f329850305ad6f32980d631fffffffffffffffad68aa6b5a2aad6b7982a8471ad6b7982a85e32
  | 39 => 0xfffffffffffffffd6b555a0000016b5bccb7563cc00000000008007ffffffffffffffeb5aaa0ad6aa8b5ade65ba0084b5ade65ba0308bfffffffffffffff5ad556d6b541dad6f32dd58f35ad6f32d80fe31fffffffffffffffad6a836b5aa0ed6b7996c2c58ad6b7996c07f18
  | 40 => 0xfffffffffffffffd23541b48d5076a59c4b6162c56a59c4b603f8c7ffffffffffffffe31888c8c6223a529e0538a0e0a529e053818ce3fffffffffffffff5ad556d6b555dad6f32dd58f35ad6f32dd0fe75fffffffffffffffad6aab631888ed6b7996eac79a94a7814e07338
  | 41 => 0xffffffffffffffffdfffff00c407f5ff7ffbfffff405140a21398c7fffffffffffffffc1ff0ff07fc3f83eaafd0ff6af83eaafd0fff63fffffffffffffffe0ff87c03101fc1f557e87fb55014502884e631fffffffffffffffce7333b39cccf9ce7e1cf38be39ce7e1cf3e33c
  | 42 => 0xffffffffffffffffff1ff9ffc7ffffd3eafff49ebffd3eaffe73bffffffffffffffffffe0ff0ff83fcffc1557ff0495ffc1557ff2119fffffffffffffffff8ffc7fe3ff1fe9ff57fc7ff57e9ff57fc7fff1ffffffffffffffffbfffffefffffebfefff7fffffebfefff7fffff
  | 43 => 0xffffffffffffffff53dd9fd4f767e47b74f39e7f5e47b74f39ff9e7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc63111fffffffffffffd294f029c4e671ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 44 => 0xffffffffffffffffdffffff7fffff5ff7ffbffffff5ff7ffbfffffffffffffffffffffefaffdfbebfffaedb77dfb5f7faedb77df3fdfffffffffffffffffe0bf85d001407c0b457e82fa55800002c842801fffffffffffffffef53babbd4eebde4771ef90b73de4771efbc636
  | 45 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbad02a8ffd7dffff5fdfb581445ba8508bffffffffffffffffad7d6feb5f5fed6f33fd5af37ed6f33fd1fef5ffffffffffffffffd5feaff57fabf65f3bfe97f3bf65f3bfebdef2
  | 46 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffbdf7fffffffff7ffffffffffffffffffffffffdd6b5547ffffffffafefdad6f32dd43845fffffffffffffffffffeb7ffffaffffffffeaf79bfffffffe9fffa
  | 47 => 0xfffffffffffffffe03981d80e607c07150e21c4d1c07150e21f18c7fffffffffffffff01cc00c07300e038a87100000e038a871060003fffffffffffffff80e205603881701c541002124701c5410078421fffffffffffffffc05302b014c0b804221c410923804221c43c210
  | 48 => 0xfffffffffffffffe7119899c4663ce52e0e794161ce52e0e7850967fffffffffffffff380cc0ce0330e7015073c0090e7015073c20093fffffffffffffff9c06006701807380a839800007380a839810001fffffffffffffffca7333b29cccf88e6e1c738be388e6e1c73e33c
  | 49 => 0xfffffffffffffffe7319999cc667ce53e0e7941e1ce53e0e78719e7fffffffffffffff394ccace5332e711d873c42d8e711d873cf08d3fffffffffffffff9ca6656701987388ec39e216c7380a839e50049fffffffffffffffce43323390ccb9c0741cf003439c0741cf0c234
  | 50 => 0xfffffffffffffffe7380019ce001ce73f00400001ce73f004080007fffffffffffffff39cccece7333e739f873ce2f8e739f873cf8cf3fffffffffffffff9ce667673999f39cfc39e717c739cfc39e7c679fffffffffffffffce7333b380cc39ce7e1cf38be39c0541cf28024
  | 51 => 0xfffffffffffffffe7389959ce265ce73f045885b1ce73f0459e11a7fffffffffffffff39c4cace7000e739f822c42d8e739f8020c0003fffffffffffffff9ce260673898739cfc1160048739cfc11630049fffffffffffffffce7030339c0c39ce7e00b002439ce7e00b10024
  | 52 => 0xfffffffffffffffe73999d9ce667ce73f0e79c5f1ce73f0e79f19e7fffffffffffffff39cc0ece7303e739f8730e268e739f8730f8c63fffffffffffffff9ce607673800739cfc3987134739cfc01060001fffffffffffffffce7300339cc039ce7e1cc000039ce7e1cc18000
  | 53 => 0xfffffffffffffffe73999c000001ce73f0e79c5f000000000100007fffffffffffffff39cccece7333e739f873ce2f8e739f873cf8cf3fffffffffffffff9ce660673998739cfc39e0048739cfc39e30049fffffffffffffffce7333b39cc0f9ce7e1cf38be39ce7e1cc3e318
  | 54 => 0xffffffffffffffff4bdd5fd2f757e17b5cf35e7dde17b5cf35ff9d7fffffffffffffff388cc4ce2331e7297073ca0b0e7297073c284b3fffffffffffffff9f067867c19e73e0aab9f804af3e0aab9f9004ffffffffffffffffce7333b39cccf9ce7e1cf38be39ce7e1cf3e33c
  | 55 => 0xffffffffffffffffff9ffdffe7fffff3fafffcdfbfff3faffff3bffffffffffffffffffe0ff0ff83fcffc1557ff0495ffc1557ff2119fffffffffffffffff7fffffdfffffd7fdffeffffffd7fdffeffffffffffffffffffffffbf3ffbefcfffebe6f5f7f9bf7ebe6f5f7fe77f
  | 56 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffffc0ffffffff00c00ffffffff063303ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 57 => 0xffffffffffffffff7bddde000001ef7bfcf7de7fc00000000108007fffffffffffffffb5ceaeed73abf5b9ec7bae2ecf5b9ec7baf9cebfffffffffffffffffffff8000007ffffffffffff80000000042001fffffffffffffffffffffbfffffffffffffffbbf7fffffffffefff
  | 58 => 0xffffffffffffffff829e15e0a785f02110fa08c91f02110fa1e3287fffffffffffffffc08f04f023c1f828207d0a420f828207d029523fffffffffffffffe007807801e07c00003e802007c00003e810881fffffffffffffffef7bbbfbdeeefdef7f9efbcffbdef7f9efbff3e
  | 59 => 0xffffffffffffffff831e19e0c787f05140fa148c1f05140fa073ac7fffffffffffffffc17f0bf05fc2f8168afd05f4af8168afd0f7b43fffffffffffffffe0bf85f801e07c0b457e82fa57c00003e852881ffffffffffffffff05fc2c000003e05a2bf417d280000000021000
  | 60 => 0xffffffffffffffff83ee16000001f07d55580be9400000000108007fffffffffffffffc1f700f07dc0f83eaaac00c00f83eaaac063303fffffffffffffffe0fa05783e817c1f5550025247c1f5550079521ffffffffffffffff07e013c1f807e0faab442a083e0faab4412988
  | 61 => 0xffffffffffffffff83fe1fe0fc07f07d55fa1fed5f07d55a21bdcc7fffffffffffffffc1f80cf07e03f83eaad10a860f83eaad105ae63fffffffffffffffe0fb85f83ee17c1f555602fa57c1f555607bda1ffffffffffffffff07dc2fc1f003e0faaab017d2be0faaa0031880
  | 62 => 0xffffffffffffffff83fe1e000001f07d55fa1fed400000000108007fffffffffffffffc1ff0bf07fc0f83eaafd05f4af83eaafd0e7303fffffffffffffffe0ff80783fe07c1f557e806007c1f557e831981ffffffffffffffff07f003c1fc03e0faabc402003e0faabc418880
  | 63 => 0xffffffffffffffff83fe1fe0ff87f07d55fa1fed5f07d55fa1ffec7fffffffffffffffc1ff0ff07fc0f83eaafd0ff6af83eaafd0e7303fffffffffffffffe0ff87f83f01fc1f557e87fb57c1f556886f731ffffffffffffffff07fc3fc1f003e0faabf43fdabe0faaa0031880
  | 64 => 0xffffffffffffffffc3ff1e108045f07f55fb1ffd400030001129187fffffffffffffffd1ff0ff47fc3fd3eeaff0ff6afd3eeaff0fff63fffffffffffffffe8ff87c21100fe9f757f87fb552943029846211ffffffffffffffff423c13d08f07f4a181fc29083f4a181fc0a548
  | 65 => 0xffffffffffffffffdefff7e00781f5af3ffbebfbff00000fa14a207fffffffffffffffe9ffcffa7ff3fa3fbafdcfffafa3fbafdcffff3ffffffffffffffff4a7e57d29f97d08cc3ee236c7d08cc3ee78ce9ffffffffffffffff97febfe5ffafe2febbf6bffbbe2febbf6bfffa
  | 66 => 0xffffffffffffffffdffff7e0ff81f5ff7ffbebfbff07d55fa1ce607fffffffffffffffeffff0fbfffcfaffbffdf0c95faffbffdf6339fffffffffffffffff7fffffdfffffd7fdffeffffffd7fdffeffffffffffffffffffffffbffffdee07f3ebfefff7ffffd6b0454b3e9467
  | 67 => 0xffffffffffffffffe3ff1f18c447fa7fd5ff1ffd54a53c0a71399c7ffffffffffffffff18f8cfc63e3fd29e07f8a4e0fd29e07f839de3ffffffffffffffff7fffffdfffffd7fdffeffffffd7fdffeffffffffffffffffffffffbffffdef77f3ebfefff7ffffd6b5e7eb3f9ce7
  | 68 => 0xfffffffffffffffff3ff9f9c0661fe7ff5ff9fff5ce02a0e7948127ffffffffffffffff5ffafad6aa8fdbfeeffaffeeb5ade65ba8708bffffffffffffffffaffd7d681547edff77fd7ff75ac0a22dd42845ffffffffffffffffc7fe3ff1ff8ff4ffabfe3ffabf4ffabfe3fff8
  | 69 => 0xfffffffffffffffffc1e01ff0001ff82aafe00801ff82aa04000007ffffffffffffffffe07f0ff81fcffc1552ef0495ffc1552ef2119ffffffffffffffffff03f87fc0007fe0aa977824affe0aa81000001fffffffffffffffff80003fe0003ff05540800003ff05540800000
  | 70 => 0xfffffffffffffffffcbfe5ff2ff9ffa6bbffe9d3bffa6bbfffc273fffffffffffffffffe0ff0ff83fcffc1557ff0495ffc1557ff2119ffffffffffffffffff07f87fc1fe7fe0aabff824affe0aabff908cffffffffffffffffff83fc3fe07f3ff0555ffc1257ff0554bbc8467
  | 71 => 0xfffffffffffffffffdbfedff6ffbfff6fbfffdd7bfff6fbfffd2f7fffffffffffffffffe8ff4ffa3fdffe9757ffa4b5ffe9757ff295bffffffffffffffffff47fa7fd1fefff4babffd25afff4babff94adffffffffffffffffff9ffcffe7ff3ff5d7fffd7e7fff5d7ffff9ce7
  | 72 => 0xfffffffffffffffffe9ff5ffa7fdffa3baffe8dbbffa3bafffe33bffffffffffffffffff2ff9ffcbfeffc5d77ff15d7ffc5d77ff379dffffffffffffffffff87fc7fe1ff7fe0eabff826affe0eabff98ceffffffffffffffffffc3fe3ff0ffbff0755ffc1357ff0755ffcc677
  | 73 => 0xfffffffffffffffffefff7ff07f9ffafbfffebfbfff82aafff4a33ffffffffffffffffff7ffb000000ffd7dffff5fdf00000000084003fffffffffffffffffb8007fee007febefc1004007febefc1021101fffffffffffffffffd3febff4ffbff4775ffd1b77ff4775fffc677
  | 74 => 0xfffffffffffffffffefe17ff0781ffafbffe0be95ff82aafe14a207fffffffffffffffff7000ffdc00ffd7df8200800ffd7df82042203fffffffffffffffffbffdffefff7febeffffafefffebefffffbdeffffffffffffffffffdffefff7003ff5f7fffd7f7fff5f7e0831880
  | 75 => 0xfffffffffffffffffefff7ffbff9ffafbfffebfbfffafbffffce73ffffffffffffffffff7ff0ffdffcffd7dffff0c95ffd7dffff6339ffffffffffffffffffbf85ffefe17febefff82fa57febefff87bda1fffffffffffffffffdfc2fff7003ff5f7ffc17d2bff5f7e0831880
  | 76 => 0xfffffffffffffffffefff7ff07f9ffafbfffebfbfff82aafff4a33ffffffffffffffffff7ffbffdffeffd7dffff5fdfffd7dfffff7bdffffffffffffffffffbffdffc1fe7febeffffafefffe0aabffd28cffffffffffffffffffdffefff7ffbff5f7fffd7f7fff5f7ffffdef7
  | 77 => 0xffffffffffffffffff5ffbffd7ffffdbeefff6befffdbeeffe7fbfffffffffffffffffffaffdffebffffedf77ffb5f7ffedf77ff3fdfffffffffffffffffffc7fe7ff1fffff4fabffd27afff4fabff9cefffffffffffffffffffe3ff3ff8fffffa7d5ffe93d7ffa7d5ffce77f
  | 78 => 0xffffffffffffffffff9ff5ffe7fdfff3faffe8dbbfff3fafffe33bffffffffffffffffffcffefff3fffff9fd7ffe6fdfff9fd7fff9dffffffffffffffffffffffffff1ffffffffffffffffff4fabffdeefffffffffffffffffffebff7ffafffffb7ddffed7dfffb7ddffcff7f
  | 79 => 0xffffffffffffffffffeff7ff03f9ffffff5debfbfff82aa5df4a33fffffffffffffffffff7f0fffdfcffffffaef0c95ffffffaef6339fffffffffffffffffff8007fc0007fffffc1004007fe0aa81000001ffffffffffffffffff3ffbffcfffffe7f5fff9bf7ffe7f5fffe77f
  | 80 => 0xffffffffffffffffffffffffff87ffffffffffffffffffffe1ffec7fffffffffffffffffff0fffffc3ffffffff0ff6affffffff0fff63ffffffffffffffffffbfdfffeff7fffffd77afefffffffd77fbdefffffffffffffffffffdfeffff003fffffebbd7f7ffffffe0831880
  | 81 => 0xfffffffffffffffffffff9fffffffffffffff59ebffffffffef7fffffffffffffffffffffffbfffffefffffffff5fdfffffffffff7bdfffffffffffffffffffffdfffffe7ffffffffafefffffffffff39cfffffffffffffffffffffd3fffff7ffffffffeb2d7ffffffffdadef
  | 82 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfcfffffffffffffffffffaefe739fffffffffffffffffffffffffe007ffffffffffffffffffc1063101fffffffffffffffffffffffe0ff3fffffffffffffff0555ffe9467
  | 83 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffefffffffffffffffd7dfffff7bdfffffffffffffffffff8007fee007fffffc1004007febefc1021101fffffffffffffffffffffffe8ff7fffffffffffffffa5d5ffeb56f
  | 84 => 0xffffffffffffffffffe017fff805ffffff040b695ffffff041ad487ffffffffffffffffff004fffc01ffffff820a820ffffff8204a623ffffffffffffffffff8007ffe007fffffc1004007fffffc1021101ffffffffffffffffffffffff8ffffffffffffffffffa7d5ffef77f
  | 85 => 0xffffffffffffffffffe01ffff807ffffff041f6d5ffffff041bdcc7ffffffffffffffffff00efffc03ffffff820ea68ffffff820dae63ffffffffffffffffff806fffe01ffffffc105cb17fffffc102f731ffffffffffffffffffc033fff00ffffffe082a183fffffe0816b98
  | 86 => 0xffffffffffffffffffeee7fffbb9ffffff5cebe3fffffff5cfce63fffffffffffffffffff5f2fffd7cffffffa6f4e9dffffffa6fe239fffffffffffffffffff8787ffe1e7fffffc17844affffffc17a114fffffffffffffffffffc03ffff003fffffe083edabfffffe0831880
  | 87 => 0xffffffffffffffffffe011fff805ffffff0401081ffffff040a5487ffffffffffffffffffb35fffecdffffffdf3bd27ffffffdf34f72fffffffffffffffffffc7a7fff1effffffe9fd45affffffe9fa535fffffffffffffffffffe013fff807ffffff4c2a083ffffff4c12988
  | 88 => 0xffffffffffffffffffe553fff955ffffff154338dffffff154af597ffffffffffffffffff2a0fffca8ffffff8aa0884ffffff8aa4328bffffffffffffffffff904fffe417fffffc500ca17fffffc502bd21ffffffffffffffffffc223fff08bfffffe0a02303fffffe0a14ab0
  | 89 => 0xffffffffffffffffffee16000001ffffff5c0be9400000000108007ffffffffffffffffff700fffdc0ffffffae00c00ffffffae063303ffffffffffffffffffa657ffe997fffffd16256c7fffffd1679569ffffffffffffffffffd02bfff40bfffffe8812923fffffe883ca90
  | 90 => 0xffffffffffffffffffefe1fffbf9ffffff5de192bffffff5dec673fffffffffffffffffff7f0fffdfcffffffaef0c95ffffffaef6339fffffffffffffffffffb85fffee17fffffd702fa57fffffd707bda1ffffffffffffffffffdc2ffff003fffffeb817d2bfffffe0831880
  | 91 => 0xffffffffffffffffffeff7fffbfdffffff5debfbfffffff5dfef7bfffffffffffffffffff7fbfffdfcffffffaef5fdfffffffaefe739fffffffffffffffffffbfdfffe007fffffd77afefffffffc1063101ffffffffffffffffffdfe3fff7fbfffffebbc3357fffffebbdcef7
  | 92 => 0xffffffffffffffffffeff7fffbf9ffffff5debfbfffffff5dfce73fffffffffffffffffff7fbfffc00ffffffaef5fdfffffff820c6203ffffffffffffffffffbfdffc0fe7fffffd77afefffe0aa977d28cfffffffffffffffffffdfec000003fffffebbd7f7c0000000021000
  | 93 => 0xfffffffffffffffffff119fffc47ffffffa7151c1ffffffa70b5dc7ffffffffffffffffff80cfffe03ffffffd30a860ffffffd305ae63ffffffffffffffffffbfdfffe1e7fffffd77afefffffffc17e314fffffffffffffffffffdfeffff7fbfffffebbd7f7ffffffebbfdef7
  | 94 => 0xfffffffffffffffffff55bfffd57ffffffb7573cdffffffb74bfdd7ffffffffffffffffffa0dfffe83ffffffdb0b962ffffffdb05fe63ffffffffffffffffffd007fff407fffffed804007fffffed821901ffffffffffffffffffe233fff88fffffff4e2a383ffffff4e16bb8
  | 95 => 0xfffffffffffffffffffff7fffd51ffffffffebfbfffffffb758e517ffffffffffffffffffffffffe23fffffffffffffffffffd38deee3ffffffffffffffffffd54ffff557fffffedd0ce37fffffedd2bd65ffffffffffffffffffea83fffaa3ffffff6e82213ffffff6e90ca2
  | 96 => 0xfffffffffffffffffff99dfffe67ffffffe79d5f1ffffffe79f5de7ffffffffffffffffffcc0ffff30fffffff3c0890fffffff3c62293ffffffffffffffffffe677fff99fffffff9e757c7ffffff9e7d779fffffffffffffffffff03bfffc0fffffffcc3a9a3ffffffcc3eb98
  | 97 => 0xfffffffffffffffffffe09ffff83fffffffe15841fffffffe0d6e47fffffffffffffffffff00ffffc0ffffffff00c00ffffffff063303fffffffffffffffffff800000007fffffff8060000000000000001fffffffffffffffffff33bfffccfffffffcf3abe3ffffffcf3ebbc
  | 98 => 0xfffffffffffffffffffe1ffff801fffffffe1fed5ffffff0418c407fffffffffffffffffff0cffffc3ffffffff0ac60ffffffff07bf63fffffffffffffffffff85ffffe17fffffff82fa57fffffff87bda1fffffffffffffffffffc2fffff03fffffffc17d2bfffffffc39cc0
  | 99 => 0xfffffffffffffffffffff6000001ffffffffebfbe00000000108007fffffffffffffffffff0ffffe01ffffffff0ff6affffffd30ce623fffffffffffffffffff87ffffe1ffffffff87fb57fffffff87ffb1fffffffffffffffffffc3fffff03fffffffc3fdabfffffffc39cc0
  | 100 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfcfffffffffffffffffffaefe739fffffffffffffffffffffdffffff7ffffffffafefffffffffffbdefffffffffffffffffffffefffff03ffffffffd7f7ffffffffc39cc0
  | 101 => 0xffffffffffffffffffff5bffffd7ffffffff57bcdffffffff4fffd7fffffffffffffffffff8ffffe23ffffffff8ffeaffffffd38deee3fffffffffffffffffffffffffe1fffffffffffffffffffff87ffb1fffffffffffffffffffffffff7fbffffffffffffffffffebbfdef7
  | 102 => 0xffffffffffffffffffffe1fffff9ffffffffe192bffffffffec673fffffffffffffffffffff0fffffcfffffffff0c95fffffffff6339ffffffffffffffffffffe7ffff987fffffffe7ffd7ffffff9e73149ffffffffffffffffffff3bffffcfffffffff3bbe3ffffffff3effc
  | 103 => 0xfffffffffffffffffffff7fffff9ffffffffebfbffffffffffce73fffffffffffffffffffffbfffffefffffffff5fdfffffffffff7bdfffffffffffffffffffffcffffff7ffffffff8eebfffffffffbbdefffffffffffffffffffffd3fffff7ffffffffeb2d7ffffffffdadef
  | 104 => 0xfffffffffffffffffffffffffff9ffffffffffffffffffffffce73fffffffffffffffffffffdfffffffffffffffbdf7fffffffff7ffffffffffffffffffffffffe7ffffffffffffffd67afffffffffbdfffffffffffffffffffffffeffffffbffffffffd7f7ffffffffffdef7
  | 105 => 0xfffffffffffffffffffffe108045ffffffffffffe00030001129187fffffffffffffffffffff842201fffffffffffffa528605308c423fffffffffffffffffffff8000007ffffffffffff80000000042001ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 106 => 0xffffffffffffffffffffff00c407fffffffffffff405140a21398c7fffffffffffffffffffff7bddfefffffffffffff5ad79facff7bdffffffffffffffffffffffbdeefe7ffffffffffffad6bcfd67f39cffffffffffffffffffffffdef7703ffffffffffffd6b5e7eb039cc0
  | 107 => 0xffffffffffffffffffffff9ce667fffffffffffffce73f0e79f99e7fffffffffffffffffffffad6aabfffffffffffffb5ade65ba9fcebfffffffffffffffffffffd6b5407ffffffffffffdad6f32d843801fffffffffffffffffffffe31888fffffffffffffe94a7814e27338
  | 108 => 0xfffffffffffffffffffffffff801fffffffffffffffffff0418c407fffffffffffffffffffffffe3fffffffffffffffffe9f57ffbddfffffffffffffffffffffffffc1fe7ffffffffffffffe0aabffd28cfffffffffffffffffffffffc1ff03fffffffffffffe0faabf439cc0
  | 109 => 0xffffffffffffffffffffffffff81ffffffffffffffffffffe1ce607ffffffffffffffffffffffffe03fffffffffffffffffffd30dee63ffffffffffffffffffffffffefe7ffffffffffffffffffd77f39cffffffffffffffffffffffffff08bffffffffffffffffffe0a35ab0
  | 110 => 0x1fffffffffffffffffffffffffff3ffffffffffffffffffffff9ce7
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 4, 0 => 0x13e7fb6142785b0465fee7572e970ce0509697354b69284f0b3f7fb6142725a03fdb0a1392d2da4a13a9c970d4b73a1cf2b9fa136142725b950db0a1392e6a84d8509cd684d85d1d4e4b86a5b5d40795
  | 5, 0 => 0xb8c65fed8509c9a4aff6c284c25d6a8c65fed6509e1b4d86a5b6142796bb465f8d8509e5aa32f7fb6142616b5465fed8509c1ad5197fb6142736d2e1a96d85d955b5d86a5b613e796a6c65fed85099db4b748cbfdc8ba6d461a96d8509e5aa3197fb61747868a3fdc8a13a9c9aa3367fb616c796c35c296d8509e5b353f7fb6142796d2e1a96d8451e5b35407fb6142796a8c65eed8509e5ad54b7fb6142786a8bfd92a13b185aa3287fb6142616c0465f8a1439e5b01197a36142796c6d2db0a13a9c9b35197f34942796c052632d8509e5b4b98a5b4142796b952dfed8509c9b0d4b6c284f2766
  | 5, 1 => 0xb5525fed8509e5b4b91a5b61426e695465fed85099db5986a5b61427968cbfda4a13a9c9b4b608cbfdd0ae69ec65fed8509cdadd197fb6142696d2e1e96d8509e5aa3197a3613a796bb465fad8509e5b4b417fb6142726ba521fed8509c9ad54b7fb6142766b9c65fed8509c9b0d72a5b6142796c861a96d8509e5ad54a7fb61427969fc65fed8509a5acd277fb6142796a8c65fcd6509e5b5b86a5b6142796c352dcad8509e5b4b86a5b6170796b9455fed8509c9aa3187fb6142706d2e1a96d8501e5aa32e7fb6142676d2d2dc4d8509e5b0d4b6c284f2776b9465fed85d1c9a4d257fb6142616
  | 5, 2 => 0x34b86a5ba10e796d2e19c0d8509e5ae54b7cb6142796a8cb1fed850985b1f86a5b6142796cd5ca86d8509e5aa3277fb616a796cd465fed2509e1b3f147fb6142726d2e3688d8509e5b0d4b6c284f2076d2e368ed8509e5b0d4b73b6142796c6c65f2d8509e1aa34b7cb6142786c5c65ecd8509e5b35147fb6142736a8c5dfed8509cdb4b8aa5b6142796d561a96d8509d5b6f85a5b6142796
  | 6, 0 => 0xd654632ff6c2b8aae00c352db0a13c801aa3197fb61426933bd464eff6c284c25e7a8cc632ff64a84f2f518cc49fed8509e5f4b86c2d2db0a13cbd4667197fb6142797a8cc5fed8509a4c2e00a8c65fed8509cdb4b74a5be5b0a13cbe96a3377fb611e797cd5ca2aff6c284f2f75a8c65fed8509e5ea34f8cbb5b0a13cbd4653267fb6142617b9daa32ff6c284f2f8bbc465fed8509e5f4b518cbb9b0933cbecea3367fb611e797a8ca5fed850984bafa5a8c65feaf439e5f69608cbfdb0a13cbd4632ff5fab542797d2d4632cb5fa84d0fa5c34e9fed8509e5f4b519e3fd82a13cbd4633087fb61425e7d2e3632f86c284f2fa5a8c65fed85b94df59518cbfdb0a850be96a31969284f2227
  | 6, 1 => 0x61a90ff6c284f2da5bccd9fed8509e5f4b86c252db0a13cbe96d5297fb6142797d2d4678ff61284f2fa5c8c65fed8509b9f67519a3fdb0a13cbe9653257fb6142617c5df232ff6c284f2f5197c65fed8509e5f4b517fb79a4a13cb802d5487fb6142796d8d4668ff6c284f2fa5bb4d1fed8509e5ea3197fb914275393ec6a3367fb6126797d2d4632ff722e8f2f518cbfdb0b9509e5f4b798cbfdb09c3cbe96ed197fb4942797d2da632ff6c284e4f8ea8c65fed8509e5c01a5a5b614279043696d5197fb4d42797cd5ca32ff6c284e4f72a8c65fed4509e5f4b8d8cbc9b0a13cbd4657197fb6142797a8c65fed858a84f2fa5c352db0a13c969ea3347fb6142793abd4632d85fa84d0667
  | 6, 2 => 0xa8d226aff6c284f2fb3a8bfd92a13c985f4b51993fda4a130bee2a3197fb6142747d2e0a32ff6c270f2fa5c1465fed2509e5f53748cbfdb0a1393d4632f46c2fd42797a8d223aff6c284f2f518cbfdf4d8509e5f19868cbfdb0a13cbedf4b86a5b6142797d8d4646ff6c284f2fa5ba465fed8509adea3197fb614ea13cbe96f1197fb6130797d654668ff6c284f2fa5c0465fed5509e5f4b51a5bbdb0a13cbe9715197fb6142797d2d4668ff6c24cf2f51a7465fed85099df4b86a5b614279373e96e94b7fb6142727d2e1a52ff6c284f2f748cbfdf6d8509c9e4d258cbfdb0a13cbd45fec9509e4ea617d9d8632ff6c284f2f51a44d9fed8509e5f57518cbfdb0a850be96d54b6c28518797
  | 6, 3 => 0xd2e1a96d85da84f2fb1a8c65b0a1461a1f4b91c352db0a13cbe97357aa5b6142797dc54696f96c284f2fb3aac65fed8509e5f4b548cbfdb0a13cbe9ec1197fb6142797d2e6a82ff6c284f2f5198c65feca509e5f4b519a3fdb0a850be6ae9487fb6142797a8c65fed8509e44cf51a5c65dad8509e5f59518cc417ea13cbedf0d51a5b6142797a8c65b0a1461d4d0fa5a8c65b8d850979f5fa5c352db0a13cbe96a3357fb6126797d2d4640ff6c284f2f51a4465fed8509cdf4b51a23fdb0a13cbe96a5197fb6142797a8cea62ff6c284f2f518cbfdb0a13c97df4b518ebfdb0933cbe96d9197fb6142797d2e1a96d850a7cf2fa5a8d1dfed8509e5f59518cb614ca13cbe8ea3197fb6142737
  | 6, 4 => 0xa8c65f6f66c284f2fa5b34a5fed8509e5f2b518cbd1b0a13cbec6a34b7cb6142797c05ca32ff6c284f2fa5a8d2dd4d8509e5f4b76a5c65b0a13cbe96e9197fb6174727dc66a32ff69284f2f5199465fed85099df71748cbfdb0a1393d4663197fb6142687d2daa6cff6c284f2f8d8cbe5b0a13c9d5ea31985bfdb0a13cbe970d4b6c284f2007a8c9e330d6c284bcf51a5be5b0a13c9d5f4b518cbfda4893cbd4632ff6c2d918797d2d4632ff6c284c6fa58cbfda4a13c9c9f4b6a8cbfda4a13cbdca32ff7cb6142797a8cc632ff6c284e4f72b1c65fed8509e5f718d8cbe5b0a13cbeaea3347fb6142797d9d4632d850a30d0f8bb2c65fed8509e5ea3458cbfdb0a13cbe96a3197fb60f2417
  | 6, 5 => 0xa8c65fed85099cbcf72a8d0e32d8509e5ea3317fb6142612f3d4696ff6c284ea727d2e1a96d8509e486fb1cd465fed2509e5ea3197fb614aa13cbec6e9197fb6142727bfd4632ff6c284f2f9ac5c5dfed8509e5f4b97c352db0a13cbde2e5197fb6142797d9dea97196c284f2fa5a8c65b0a12f11df677b8cbfdb0a13cbe96d5197fb6142717d2d4632d859a84d0fb3bd465fed8439e5f177a8cbfdb0a13cbe971b197b36142797cd465fed2509e4eafa5c352db0a14d9e5f2d518cbfdb0a13cbe66a3197fb6142797d8e3632f96c284f2e00d2d4632d85091db4b51983fdb0a130be96a3296c28518617005ca32ff6c284e4d668cbfdb0a13c975f55a5c352db0a13cbe2ea3327fb6142617
  | 6, 6 => 0xd1d462eff6c284f2f5198c65fed2509e5ea3197fb61427939be970d4b6c284f22e7a8c65fed8509c0c2fa5bc459fed8509e5ec1197fbedb0a13cbd46330c7fb6142797a8c65fed8509e4c0f72acc65fed8509e5ed1518cc35b0a12f3e2f0d197fb6142797db5da32ff6c284f2f7cb9465fed8509e5f17197fb614279393dda32ff7db6142797c5daa32ff6c284f2f518cc45fed8461e5f4b6a8cbfdb0a13a3e96e9197fb61426a7c354690ff6c284f2f72a8c65fec9509e5f4b748cbfdb0a1373d464eff6c284f25b7d4d4632ff6c2e8f2f6da8c65fed8509a1c01a5c352d427917354690ff6c284f2727b954633096c284f2f8d8cbfdb0a13a9c9ed551a43fdb0a13cbe96a33a7fb5542797
  | 6, 7 => 0xd2d4632ff6c2846cf519fc65fed8509e5ea3408cbfdb0a13cbe96c1197fb615ca17c954632ff6c284f2fb5b552dfed8509e5ea33a7fbed84a13cbe96b3167fb6142797d9daa96ff6c284f2fa5c35d296d8509e5f4b518cbfda4ac50bec31b197cb6142797a8c65fead509e4b4f518cc3dfebf509e5ea31984b61427933be96a3196c2d118797006cf0d4b6c284f2db0a8d2df2d8509e5f11518cbfdb0a13cbe2ea3187fb6142797d2d4632ff6fa84f2f94a8c65fed8509c1f63519b3fdb0873cbe971b197836142797d2d4632ff5224cf2f51a8465fed8509e5ea3297fbedb0a130bdaa96ff6c284f2757a8ce632ff6c284f2fa5c352db0a13c821c0186a5b6142793ab6970d4b7436142797
  | 6, 8 => 0xd2de232ff69284f2facbb465fed8509e5f4b518cafd4287343ecaa3347fb6142797d8d8232ff6c284f2f5196465fed8509e5ea3347fbedb0a13cbe96a3195faa542797d2d4632d8509fcd0f9fa8c65fed8509c9ea34c8cbfdb0a13cbe4ad5197fb6142797d9dda32ff6c284f2f608cbfdb0a13c9d5ea348923fdb0a13cbe96a32986b61425b7d8dda32ff6c284f2f72a8c65fed8509a1f3f518abfdb0a13cbe96a32d7fb6142617d2d7232ff69284f2f90a8c65fed8509e5f3572a5bfdb0a13cbe96ef197fb6142797bb465fed8509e4eaf9aa8c65fed8509cdf4b518cbfdc2a12cbe2ea3197fb6142737d2d9a330d6c284bcf72a8d2dd2d8509e5f4b748cbfdb0a136bee2a3197fb5942797
  | 6, 9 => 0xd2e1e32ff6c284f2fabbb465fed8509e5f4b938cbc9b0a13cbe970d4b6c2850e797d2d4652ff6c284e4f5193c65fed8509a1ea3197fb614279123e2eb9197fb6142797b5465fed8509d4e4f86a8d2db0a13c9d5f4b768cbfdb0a850b8034b86a5b6142436d2d7e32ff6c284f2faca8bfdb0aa509e5f0d728cbfdb0a13cbe2e32ff7cb6142797d9d8e32ff6c21cf2fb3d2e1a96d8509e5f21868cbfdb0a13cbecea3297fb6142617a8ce9fec2509e4eae00dbe1a96d8509e5ae5197fb614279393dcad5197fb6142797d658232ff6c284f2f6ea8c65fed8509e5ea3487fbe5b0a13cbe970d4b6c284f2757a8c6606ff6c284f2f5194bfdb0a13a985efd518cbfdb0a13cbecec1197fb6142797
  | 6, 10 => 0x34b6b8cbfdb0a13cbd4690ff6c284c25e7
  | 7, 0 => 0xa8c65f6d850a30f25e8d2d4632ff6c285047980069632ff3c8e05c1270069632d85090c54127d2d4632ff6c2850a798d2d4633096c284f25a8d2e1a32ff7cb6142798d2d4632ff6c24918798d2d4633046c284f2558d2d4632ff6c284f2598d2d4632ff6c2f942798a8c65fed850984bc5d8d2d4632ff6c2d142798003fdf6d8509e452127d2d4652ff6c284c25e8d2d4632ff6c28506798d2d4632ff6c284f2318005caa3197fb60f2387d2e4ed5197fb6142798d2e1a32ff6c284f2088d2d46330d6c2851e5e8d2d4632ff6c24cf23a8a8cc632ff6c284f2168d2d4632ff70b254279800546330f7fb6142797d2d4632ff7836142798d2d4671197fb6138798d2d4632ff6c284f2378c5d4632ff6c345427980069632ff5090c5c127d2d4632ff6c24cf2528a8cda32ff6c284f2758
  | 7, 1 => 0x54632ff69284f2757d2d4632ff6c284f2158d2e6aa3197fb6142748d2e1ae9197fb6142798a8cd632ff6c284f27580054632ff7db6086387d2d4632ff6c284f23d8a8d2232ff6c284f25580069632d83c8e054127d2d7aa3197fb6142798d2e6aa31986b61425e8d2d4632ff6c285227980069632ff6c284d0127d2d4632ff6c284f23a8d2d4632ff6c33142798d2d4632ff6c284f2148d2ca64b197fb6142798d1d4691197fb6142798d2d4632ff64a84f25a80069664ff6c284c2127cd54663197fb614279800696a2ff64a84f2297d2d4632ff6c284d0598d2e76a3197fb6142798b954632ff6c30942798d2d4632ff6eb614257800696a33a7fb0942797a8c65fefb6c284f23c8b954632ff6c2850e798d2d4632ff6c284f23b8c5d4632ff6c2851e798b954632ff6c284f2298
  | 7, 2 => 0xc5d4632ff6c284f24380054691197fb6142437d2d4632ff6c284f26b8c5d4632ff6c2fd42798d2d4669197fb6142798d2d4637197fb6142798d2e06a3197fb61427980054663197fa84f22e7d2e02a3197fa850e798d2d466d197fb6126798d2d4632ff6c2850c798d2d4668ff6c284fe798d2d8232ff6c284f255800696a3197fa84fc797d2d4696ff6c284f2728d2d4632f56c28518798d2daaa34b7fb6142798d2d4696e96c284f2558a8c65fefb6c284f2728d2d4632ff6c34142798a8c65fed850a78f2758b554632ff7db6142798d2e0ea3197fb2542798d2d4632ff6c284f2648d2d6aa3197fb6142798a8cc632ff6c2fd42798d2d466f197fb6142798d2d4632ff6c284f2308006970d51a5b6142797a8d2e32d85fa84f2758d2d4632ff6c284f2658a8d2232ff6c284f2138
  | 7, 3 => 0xd2d4633007fb6142798a8c65fefb6c284f2208d2d466cff6c28516798d2d4632ff602850e798003fdb0a13c8a450127a8c65fed8509e4381b8a8c65fed8509e4ea3f8b2d4632ff6c284f27580054691197fb60f2387b954632ff6c284f25a80062ea3197fa84f22e7b954632ff74b6142798a8c65fefb50a1cf25a8005caa2ff6c284f2297d2d4632ff6c284f25c8d2d6ea3197fb6142798d2daa32ff6c284f25e80054663196c284f22a700465fed8509d486127d2d4632ff6c284f2498d2d4665197fb4942798d2daa32ff6c2852e798a8c65fed8509e4ea4880066ae5197fb6142797d2e3632ff6c284f2728d2d4632ff6c284f2258b4d4632ff7db614279800696a31986a84bc2e7d2e36d5197fb6142798d2d8a32ff6c284f2558a8c65fefb6c284f2578c354632ff7db6142798
  | 7, 4 => 0xd2d4632ff6c2f14279800695b0a13c8a852127a8c65fed847a30f2758d2d4632ff6c284f20f8d2d4632ff4621cf25a8d2d4632ff6c284f20a800696a34b74b60f2387d2e6aa34b7cb6142798d2d462cff6c2850e798d2d4632ff6c284f24d8a8c65fed869284f27580062ea3196c284f22a7d2e8aa3197fb61427980054633077fb6142797d2e1a32ff6c284f25e800696a3197fb6126437a8d2232ff6c2850e798d2d4632ff6c284d055800465fed83c9d470127c5d4632ff6c284f2068b954632ff6c3394279800695fea13c8b852127d2d4632ff6c2c142798a8d2232ff6c284f2678a8c65fed8509e444218d2d46330a7fb614279800696a3167fb60f2387a8c65fed8509e4ea51800696a34b74b6142437d2dda32ff6c2850e7980054632fb509e45c2a7d2d4632ff6130142798
  | 7, 5 => 0xd2d4632ff6d3614279800696a3196c10c702a700696a2ff6c284f2257d2e6ac7197fb6142798d2d4632ff6c284f2178d2d4632ff6c284f2468c154632ff6c284f275800696a3347fb6142797d2d4632ff78b614279800545fefb6c1e470297cd63632ff6c284f2758d2d4632ff6c24d0e798d2d4632ff6c31d42798a8c65fed8509e4ea4c8d2d4632ff75b6142798d2d8232ff6c2850e79800696a3197f90c702e7d2d4632d85fa84f2688d2d4632ff6c2f542798d2d4ea3197fb6142798d2d4696e96c2850e798d2e6b1b197cb6142798d2d4632ff6c28532798d2d4632ff6c284f2428cd54696ff6c284f275800545fefb6c28486297d2e82a3197fb6142728b454632ff6c284f25e8d2d4632ff6db6142798a8d2232ff6c32142798d2d4647197fb6142798a8cc632ff6c284f22a8
  | 7, 6 => 0x3fdb0a13c9d452127c5d4632ff6c284f2708d2d463f197fb6142798d2d4632ff6c31142798d2d5aa3197fb6142798d2d4632ff692850a798d2d4632ff67a850e798d2d4632ff572850e5a80054690ff6c284f2297d2d4632ff6c2850e688d2d4632dd6c2fd425e8d2e1a32ff6c34142798d2d4664ff6c2850e618d2d92a3197fb614279800696a3196c284f6797bd54632ff6c284f2758d2d4632ff6c2a5427980054632d8509f0f22a7d2ddaa3197fb6142798d2d4632ff6c284f2458d2d4632ff6c284f2028d2d4632d850a30f222800696a3197fb60d0387d2d45fed8552850e798d2e6ae9197fb614272800696a3327fb60c2387d2d4632ff6c284d0468b954632ff6c28518798d2d4674ff74b6142798d2d463d197fb61427980054633137fb6142797d2d4632ff6c284f2348
  | 7, 7 => 0xa8c65fed8509e4ba518d2d4632ff6c2c942798d2d45fed850a4cf2618c5d4665197fb61427980054632ff6c1d48638700696a2ff5090c5c297a8cc632ff6c31542798d2d4632ff6c2e8f2728d2d4632ff6aafd42798d2d4632ff69284f2308d2d4632ff6c2a142878d2d46531986b61425e8d2d4632ff6c24cf25a8a8c65fed8509e4ba48800545fed85090c52287d2e1a32ff6c284f2558a8c65fefb6c35542798d2d4632ff6c284f6798d2d82a3197fb6142798d2d4632d847a30f25e8a8c65fed8509e4ea3c800696a2ff64a84f2617a8c65fed8509e40a048d2d4632ff6c284f20b8a8c65b0a1461e4ea5e8a8c661eff6c2850e798b954632ff6c284f2618d2d4633066c284f2578d2e6b01197fb6142798d2daa32ff6c284f255800696a3197fb60f23a7d2d4632ff6c284f2568
  | 7, 8 => 0x54632ff6c284f2167d2d4632ff69284f2558d2d4697196c284fe798c6d4663197fb6142798d2d4632ff6c284f22b8b4d4632ff6c284f2758c354632ff6c284f275800696a2d83c8e054297d2d8ea3197fb610e798d2d462cff6c285187980054690ff74b614279700696d5197fb60f2387006970d197fb61424370069632ff6c284f20d7d2d4632ff693054279800696a2ff6c284d0297a8d2232ff6c28518798d2d4633057fb6142798d2d4632ff6c21cf21e8a8c65fed8509e4ea728b554632ff6c284f275800696a2ff3c8e05c297d2de632ff6c28518798d2dda32ff6c2851879800696a2d85090c5429700696d5197fb6142437a8c65fefb7ab614279800545fed83c8e052287d2d4661197fb6142798d2e6a32ff6c28538798b954697197fb6142798d2d4653196c28518798
  | 7, 9 => 0xb4d9ea3197fb6142798c5d4632ff6c284f25e8a8c65fefb6c284f2508d2d4645197fb610e798a8cea32ff7db614279800546330d6c284bc5d7d2d4632ff7c3614279800696a3196c28518687d2d4632ff6c335427980054632ff6c284d0667a8c65fefb6c319427980054632ff6c2b542797d2e1a32ff6c2850e798d2d4632d850a30c25e8d2d4632ff6c284f2098d2e6aa3197fb25427980054632a13c9d45c2a7a8c65fed8509e4ea208d2d9a32ff6c284f25e8d2d4648ff6c284f2618d2d4632ff6c284f20e8a8cc632ff6c284f25e8a8c65fea1439e4ea5a8a8c65fed8509e4ea688d2d4697195fa850e798d2d4697197cb6142798006970d197fb60f2387d2e0ea3197fb6142798d2d4652ff74b6142798d2daa32ff6c2850e798d2d4632ff6c270f2558d2d4674ff6c284f2618
  | 7, 10 => 0xd2d4632ff6c30938798d2d4632ff6930942798d2dd232ff7cb6142798a8c65fefb6c284f2228d2d4632ff6c28520798d2d4632ff692850e7980054632ff6c284f8797d2d4632ff69284f2298a8c65b0a1461e4bc5d8a8c65fed8509e4ba5b800465f6d8509e454127d2d4632ff6c28d4279800545fed83c9d470297d2d4652ff6c284f25b800696a3197fb48f2387d2d4632ff6c284f26a8d2d4664ff6c28518618d2d4632ff6c284f24f800696a31984a84f22e7d2e02a34b8cb6142798a8cc632ff76b6142798a8c65fefb6c284f24a8d2e6a32ff6c33d4279800465fefb509e45c127d2d4632ff64a84f243800545fed8509d48629700696330d6c284bc127a8c9232ff7db6142798d2d4632ff6c284f26e800696a3197fb4942437d2d4632ff6c28528798004c632ff6c284f2127
  | 7, 11 => 0xd2d4639197fb6142798cd54632ff6c284ea728a8cc632ff6c284f2558d2d4696d850a30f26180054632ff7a36142797cfd4663197fb6142798d2d4632ff6c2ad42798a8c65fefb612fd42798d2d4652ff6c284f2618a8c65fefb5fa850e798d2d5ea3197fb61427980069632ff6c284f2087a8c65fefb7cb61427980054633087fb6142797d2d4632d8532850e798b1d4632ff7db61427980054632ff6c284f20c7d2d4632ff7336142798a8c65fefb6c284fe798d2d4632ff6c284f22f80054690ff6c284f2617006971b197cb6142797d2d4632ff6c2a1428c8d2e6ea3197fb6142798d2d4632ff6c28500798d2d4632ff7936142798d2d4632ff6c284f26280054632ff6c284f2067d2d4668ff6c2850e798d2d4632ff6c284f24b800696a34b7cb6142797d2d4632ff6c30d42798
  | 7, 12 => 0xd2de2e9197fb6142798d2d4632ff6c2852a7980054663197fb6142437d2e36b9197fb61427980054632ff64a84f2757d2e6aa33a7fb6142798c054632ff7db6142798d2d4633105fa850e798d2d466cff6c23d18798d2d4632ff6c284f2018005caa3196c284f22a7d2e92a3197cb6142798d2df6a3197fb6142798cfe6aa3197fb614279800696a2ff69284f2297d2daa32ff6c28518798d2d4633106c284fe798d1e6aa3197fb6142798c5d4632ff6c284f25580054633096c284f2757a8ca632ff7db6142798d2d4632ff5fa310e798ae54632ff7db6142798d2d463aff6c309427980069735197fb4942797005462cff7db6142797d1e2ea3197fb614279800696e9197fb61427270069632ff6c284f2117b4d4632ff6c284f25d8d2d4632ff6c2b942508d2d4632ee6c28518798
  | 7, 13 => 0xd2d46330d6c284bc298d2d466d197fb610e798a8c6a32ff6c284f2758d2d4632ff6c284f2538a8c65fefb6c284c25e80054664ff7db6142617d2d4697197736142798b954633157fb6142798a8cc632ff6c2850e79800695fed85090c521270069632ff6c284f210700696a31986b6142487d2daa32ff79361427980054632ff7d9e4702e70054632fb6c284862a7d2d4632ff6c28508798b954632ff6c284f22a800696a2d8509e8f22a70062ea3197fb6142437b954632ff7a36142798d2daa32ff6c284f2728a8c65fed850a4cf2758cd54691197fb6142798b954632ff6c284f20c80054632ff6c284f2707d2d4632ff6c284f21f8d2d4632ff6c284f2198d2d4632ff77b6142798d2d4632ff6c284f2548d2e6aa3197fb5942798d2e1a32ff6c28518798d2e1a32ff6c284f26e8
  | 7, 14 => 0xd2d4632ff6c284f21d80054632ff6c2d942797d2d4632ff71b4942798d2d4632ff6c285107980054691196c284f22a7a8c65fed8509e4e26f800696a3197fb611a437a8d3e63197fb6142798d2e26a3197fb6142798d2df2e9197fb6142798a8c9232ff6c284f2758d2d4696e96c284f2438d2d4632ff6c284f26d8a8c65fef579b6142798d2d46330d6c284bc518d2e72a3197fb6142798d2d4668ff6c28518798d2d4632ff50a1cf2578a8c65fed856a850e798a8c65fed8509e4ea5080054633017fb6142797d2e36f1197fb6142798c5d4632ff6c2850e798d2d46330d6c284bc488c5d4632ff6c284f2298d2dd2a3197fb2542798a8d3a91197fb6142798a8d2232ff6c284f2438d2d4632ff6c284f2238d2d4665197fb2542798d2d46330d6c2850e5e8bc54632ff7db6142798
  | 7, 15 => 0x34b86a5b6142796d2d4632ff6c284d04380066b17197fb6142797d2d4632ff6c284f235800696a30d6c284bc297a8c65fefb6c33d42798d2e470d197fb6142798d2e6aa34b6c28518798a8c65feee7636142798d2d4632ff6c284f2038d2d4632ff6c28942798d2d4677197fb6142798d2d465b197fb6142798d2e6aa3297fb61427980054662ff6c284f2297be54632ff7db6142798d2d4632ff6c284f2408a8c65fed8509e4ea228d2d4632ff6c284f20d8d2d46330d6c284f2228cadcaa3197fb614279800696a3197fa4cf22e700696a3197fb6142467d2d4632ff69284f261800465b0a13c9d4541270066aa3487fb6142797a8c65fefb6c284f21c8a8c65fed8509e4ea71800696a3166c284f22a7d2e6aa3197fb6142688d2dd2b3197fb6142798d2d4632ff6c284f2188
  | 7, 16 => 0xd2d46330e7fb6142798a8ca632ff6c284f2758d2d4671197fb6142798d2d4632ff7536142798d2d468d197fb6142798d2dda32ff6c284fe7980054632ff76b6142797d2d4632ff6cb614279800696a3326c284c22a70061a32ff7db614279700696a3193c8e05c2a70069632ff64a84f2127d2dbea3197fb6142688a8c65febf50a1cf2758a8c65fef96c284f2758a8c65fefb773614279800545f6d8509e45429700696d54b7fb6142797d2d4632ff64a8506798a8c65fed8509fcf2758c5d4632ff74b6142798d2d8232ff6c284f25080062ea2ff6c284f2297a8c65fefb6c284f2058005aa32ff7db61427970069633096c284f2127d2dbea3197fb6142798d2e36f9197fb6142798d2d462cff6c284f22a8d2d4648ff6c284f2588d2d4632ff67afd42798d2d4632ff6c284f2328
  | 7, 17 => 0xbc54632ff6c284f2758a8c65fed8509d4c25e80067ea3197fb614279700545b0a13c8a8522870068ea3197fb6142797d2d4632d8509fcf25e80054632ff3c9d4702e70054632d8509d4862a7d2d4683197fb6142798d2d4632ff6c2490e798d2d4632ff6c270f2538a8c65fed8509e47e3e8ba54691197fb6142798d2daa32ff6c284f20d8d2d4697357fb6142798d2e6ad3197fb6142798a8d2265197fb6142798a8cd632ff7db61427980054632ff6c284ea727d2d4632ff6c284f22d8d2d76a3197fb6142798d2d46971d7fb6142798a8c7632ff7db6142798d2d4664ff6c284c22a8b954632ff6c284f25e8d2d4632ff7b361427980054696e96c284f2757d2d4643197fb6142798d2e36a3196c284f222800696a3197fb60f2397d2d4632ff6c284e2618d2d46330d6c284bc5b8
  | 7, 18 => 0xa8c65fed8509e4ea1c8d2dd2a3197fb6142688d2daa32ff6c284f22a8a8d2232ff6c284f25e8d2d4632ff6c28534798d2d4665197fb6142688d2d4632ff6c2852c798006970d196c284f22a7a8c65fed8509e4d0668d2e7aa3197fb6142798d2d4632ff6c284f2278a8c65fefb6c284f23f8d2e6ae94b7fb614279800696a31984b6142437d2d4632ff439e4b4558a8d2e63197fb6142798cd5d232ff7db614279800465fefb6c2848612700696d5196c284f22a7a8c65fefb6c284f248800696ed197fb6142797d2d4665197fb61427280054632ff6c284f2137c5d4632ff6c284f2618d2d4632ff6c284f22c8d2da6a31986b61425e80054633017fb6142437d2dd2a34b74b6142798d2d4632bf50a1cf25e80054632ff6c284ea687d2e1a32ff6c284f2438d2d4632ff6c284f2088
  | 7, 19 => 0xc5d4633177fb61427980061a32ff6c284f2757005caa3197fb6142437d2e36a3327fb614261800696a3297fb6142617d2d4632ff6c284f24480069696e96c284f2127d2d4632ff6c284f26c8a8c9e32ff6c284f25e800562a2ff6c284f229700545b0a13c9d454297a8d2dfed8509e4ea618d2d466aff6c28502798a8c65fed8509e4ea058005aa32ff6c284f2757d2d4632ff6c284e45e8acd4632ff6c284f2758d2d4632ff6c284f24e8a8ca64d197fb61427980052232ff6c284f2127a8ca632ff6c284f25d80054632ff6c284f26770054662ff6c284f2617d2d4632ff6c284f21a8ca62ea3197fb6142798cfdcaa3197fb6142798d2d4633096c2850e798d2e86a3197fb6142798d2d4632ff6c2a1427f800696c1197fb6142797d2d4632ff69284f2438d2d4653197fb6142688
  | 8, 0 => 0x34b6a8cbfdb0a13cb802a3197fbedb0a13c986001a5acd4632ff6c284f31a5a8c8a32ff6c284f255900002a3197fb60f2751c38034b518cbfdd2a13c8ba00000d2d45fea13c8b852e00d2d4632ff6c33d4279800002a2ff6c284f2291438034b7ca8c65fed8509e600000a8c65fed8509d486e00d2c65fed8509e4bc128d2d4632ff74b61427921c8034b517fb614279218a634b518cbfdd2d85fa84f33a5a8c65fed861284f22a900696a2ff6c2fd427914c696a3197fb6142873c8aa74b518cbfdb0a13c8a853200d2d4632ff6c284f21c80054632ff7db61428c3cc002a3197fb6142792f176001a5a8c65fed83c8e0551a5b1d4632ff6c284f2559d2d4632ff6c2850e79284e9735518cbfdb0a13c96a401a5cd545fed8509e453000d2d4632d861284f22a800696a3196c2850e791540034b518cbfdb0a1218aa001518cbfdb0a13c9d4ab000d2d4632d8509e454298
  | 8, 1 => 0xd2dd2a3197fb61427914ce96a3197fb6142792f15674b5199465fed850a1cf33a5a8c660cff6c284f25a9d2e6aa3197fb6142793948034b74a8c65fed83c8e234b518cbfdb0a13c968553a5a8c65fed8509e4b44a9d2d4632ff6c285187921c8034b517fb614279150a634b8da8c65fed8509e4ab3a5a8c661aff6c30942799d2d4632ff6c2fd428c3cce96a31986bfdb0a1439e6401a5a8cca32ff6c1e4711a5a8c661aff6c284f2299d2d4632ff6c284f25a2848034b519b465fed8509e6001a5a8c661aff6c1e471000d2d72a3197fb6142438000034b868cbfdb0a13cbe96a3197fb6142873f9e6401a5a8c65feee6c284f31a5cd54632ff6c2851879900696a3196c284f25a154002a3197fb6184a13c9d6001a5a8c65d2d8509e45500000696a2d8509e4542970054632ff6c2850e793ac0034b51a5bfdb0a13c986001518cbfdb0a13c9d453000d2d4632ff6c284f2058
  | 8, 2 => 0x696a3197fb6142792440034b518cb614279308aa34b78a8c65fed850a1cf33a5c6d4632ff6c30942799d2d4697197fb61427921ce971b518cbfdb0a1439e6401a5a8c65fed83c978711a5c6d4632ff6c284f229900696a30d7fb61427914c0034b518cb61427d3c8aa001a5c6d4632ff6c1e471000d2d4632ff509e4c22e800696a3197fb61425e21c0034b518cbfdb0a14f1e634b518cbfdb0bf509e4af200d2d45fed8509e4521e8d2e6aa34b8cbfdb0a13cc802a3197fba5b0a13c9d600000a8bfdb0a13c9d452e00d2e36a3197fb61424380069632ff6c284f2550940034b51a5c65b0bf509e634b518cbfdb0bf509e4c3200d2d4632d850a30f22a8000034b518cbfda4a13cb8034b519ac65fed8509e6001a5a8bfdb0a13c8a4451a5ba54632ff6c3094279900696a3197fa8518791740034b518ec65fed8509e634b74a8c65fed850a1cf33a5a8c65fed8509e4b4589
  | 8, 3 => 0x54632ff6c284f27530c0034b8da8bfdb0a13c8a6001518cbfdf6d8509e4871a5a8c65fed850a311679900697358d8cbfdb0a13cc0034b518cbfdb0a13c93234b518cbfdb0a1461fcf3200d2e6aa34b7fb6142798d2d4632ff6c284f25e28c8034b197fb6184a13c84a0019aa8c65fefb6c284f3000d2d4632ff6c23d187980069632ff6c2850e790940034b197fb6142791484a001518cbfdb0a1461e4eb1a5a8c65fed8509e4c22a900696a3197fb61a4a13cc696a3197fb6142792f12240000d2c65fed83c8e024e00d2d4632ff6c284f2518d2dd2a3197fba5b0a13cc8034b51a5c65fea13c8ba001a5ba545fed8509e4531a5a8c65fed861284f25e900696a3197fb6142791fc0034b65a8c65fed8509e634b518cbfdb0a1439e4bd200a8c65fefb6c2851e798d2d4632ff6c284f25e14c8034b51993fdb0a13c8a6001a5cd5d232ff6c284f30000069632ff6c28486127
  | 8, 4 => 0xd2d4697328cbfdb0a13cce96a3197fb6142792a94674b518cbfdb0a13c978b720000696a3197fb60863870069735518cbfd42791740034b517fb61427914872001a5a8c65fed8509e479000d2d4632d850a30f25e8d2d4632ff6c30942792ace9735518cbfdb0a13c90e74b518cbfdb0a13c95453200d2d463b197fb6142438d2e9335518cbfdb0a13cc8034b197fba5b0a13c84a00000d2bfdb0a13c8a424e00d2d4632ff50a3cf22e80054697197fb6142793ac00001518cbedb0a13c8a9c0000c5d4632ff6c284f2e00d2deaa3197fb6142798d2d4632ff6c2851e7921ce96a3197fb617ea1479e6401a5a8c65fed850a48f30000054632ff7da84f22e7d2e6aa3197fb61aaa13cce96e9518cbfdb0a1461e674b518cbfdd2d8509e4bd200d2d4632ff6c284aa43800696a2ff6c284f25e14c00001a5a8c661ad850979f4b5199465fed850a30f32000054663197fb6142797
  | 8, 5 => 0xd2d4632ff6c284f243154e96a3197fb6142873c8fe401a5a8c6a32d8509e4551a5b4d4632ff6c284f25e9000034b518ca84f22e1538034b518cbfdb0a13c882001a5a8c65fea1439e4b5000d2d4632ff6c284f2688d2d4675197fb617ea13cce96a3197fb6142793097a74b518cbfdb0a13c968ab3a5a8c65fed8572850e799d2d4632ff74b6142792ac8034b517fb6142792a8a634b518cbfdb0a1439e4533a5cd54632ff6c284f22a900696a3196c284f2431540034b69a8c65fed8509e6001a58cbfdb0a1461e425000d2e1aa3197fb6142798d2e36a3197fb61427930c8034b518cbfdb0791c0a6001a5a8c65fea13c90c5d000d2d4632ff6c284f272800696d5518cbfdb0a13cc696a3358cbfdb0a1439e6401a5a8c65fed861284871a5ba54697197fb614279900696a3197fb61428721c0034b518cbfdb0a1218a6001a5cd54632d8509e4551a5a8c65fed850a30f25e9
  | 8, 6 => 0xd2e36a3197fb61427921ce9735518cbfdb0a13c97a401a5ba54632d8509e455000d2d4632ff7ab614279800696a3197fb61426121c00001a5a8c65fec9509e5c01a5a8cca32d8509e4551a5a8d2e32ff6c284f2559d2d4632ff6c285187914c80001a5a8c6612d8509e5c01518cbfdb0a13c9d45500000465fefb6c284f2127d2e02a3197fb617ea13cc8034b518cbfdb0a14610e34b518cbfdb0a13c984ab200a8c65fefb6c284f25e800002a3196c284f275153e97355199465fed8509e674b518cbfdd2d850a1cf33a5a8c65fed85fa84f233900696a2ff6c2850e7914c69735518cc35fed8509e6401a5a5c65fed8509e425000d2d4632ff6c1e4b4388d2e6aa3197fbe5b0a13cc8034b518cbfdd2d85090e00000d2d45fed85090c52e00ba54632ff7db614279800696a319813fdb0a121c00335518cbfdb0a13c9d60015199465fefb6c284f3000d2c65fed8509e4c2128
  | 8, 7 => 0x2a3488cbfdb0a13cb8034b9aa8c65fed85090e001518cbfdb0a13c9d4bd000d2d66a3196c284f22a800696a3197fafd42873cc0034b518cbfdf2d8509e6001a5a8d2dfed8509e453000a8c65fefb6c2850e79800696a3197fb61427f3cc002a3197fbedb0a13c8a6001a58cbfdb0a13c8a825000c6d4632ff6c284f275800696a3197fb61427911400001518cbfdf6d85090dc0000d2c65b0a13c8a824e00d2d4632ff6c284f2718d2e6aa3197fb61427902c8034b5192465fed8509e6001a5a8c65b0a13c978551a5a8c65fed850a30f25a900002e5518cbfdb0a13cbe96a3197fb75b0bf509e674b51a5c65fed850a1cf3200d2d4632ff6c284f25080054632ff7db6142792ac0034b197fb6142792184a001a5a8c6a32ff6c284f31a5ba54632ff6c284f22a9d2d4632ff6c2850e7930c8034b51a5c65fed85090e34b5199465fed8509e455200d2d4632ff6c28526798
  | 8, 8 => 0x34b518cbfdb0a13438034b78a8c65fed8509e6001a5a8c65fed850984bd00000696a3327fb6142617000034b518cbfcf23817380001a5a8c65b0a1218a9f4b518cbfdb0a1439e487200d2cca32ff6c284f2128d2d4632ff6c284f24314ce96a319883fdb0a1439e6401518cbfdf6e96c284f300000545fefb6c284f229700696a3197fb61428e3cc0034b1986bfdb0a13c84a34b5194c65fed8509e4bd3a5cd54632ff6c2850e799000034b51a5ba5b0a13cbe96a3197fb614287409e674b8da8cca32ff6c284f3200d2d4653197fb61427980000232ff6c284f2750938034b5ca8c65fed8509e600000d2d462cff6c284f2fa5d066aa3197fb6142799
  | 9, 0 => 0xd2d4632ff6c284f25e8d2e36a3197fb6142798d2dd2a3197fb6142798d2d4665197fb6142798d2d46330d7fb61427980054632ff6c284f2757d2d4632ff6c284f22a800696a3196c284f22a7d2d4632ff6c284f2438d2e6aa3197fb61427980054632ff7db6142797d2d4697197fb6142798d2d4632ff6c284f2618d2d4632ff6c28518798d2d4632ff74b614279800696a2ff6c284f2297d2d4632ff6c30942798d2d4632ff6c2850e798d2d4632ff6c284f229800696a3197fb60f238700696a3197fb6142437d2d4632ff6c284f25580069632ff6c284f2127
  | 10, 0 => 0x696a3197fb6142797
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 4, 0 => 0xfc109a62eb55369cad0efe5f79231d7f6a1e95bd685ecb9a474b571e3978c1ee2fe7ecac2c82ce471befa44f051a44070150e429
  | 5, 0 => 0xb96d28d9b88db83cb3c355deaf8d7aaaaebbe6a9ad151918ab2cf6f2a77ddf0b95fb7c2094845c4e91fc1af58e1fe2bc8b15a65786e3cd3b8630cc918575d6b181e4de0d7dbc23f975ba27e16d1cee0465a2e52c610cf7e35c26f78359591a09527bc07c523f63b84dd87bfa4d40fffa4c4e65f84054adda3c0fa7183b2355063a41fb1b38a334943787c5e035f21ca533701c823301f6be31669b8c2e87a9342ce7f0352cb36c632ca028de2c564cfa2af07d5d275a5c01263cdec325c55c082420b81e2301d99521685ac021420f721ce0a2ea148f2e4b11ae2a221184f1a61159094f10df32f910b0c5aa0eaecc560e899fbe0ba2c9ea0714c61605d252ad
  | 5, 1 => 0xfb38a46aebbb1330e9a3513ae96af84be6d7f7b0e566121fe209d530e093ad0ade100339da1b5656d9f88ff0d5bab993d4f43e6dd3a462e2cea32791ce1507bcca17badcc62ada1dc2c07716be9e401bbc322f9f
  | 6, 0 => 0x234185c322712324222aba522227455320b2e9321ffe47c71fa09beb1ec982951e8111b11e4a7d4b1e277ffc1d27ee861d046f3c1be30fd51b157f151b122ede19b4da20198b97af1967357e19148cd1184a9157180d680818044ca017ba44b8162bd2471603f5cb14bfb7f1143e9917137d8d2a12d09bfd1294185f125e0b0611f3d2cb108382200f3b3b120f2d52b00ee13ba90e6dabdf0e45d3e90ddb5b4c0d7816130c57f5e80bef31190b84cecb0b5f04540b03c9190a0979e909b4af0f096a2e8f07fb6a0507d57c75074b314d07348e9d06977163068555e505ef01970511bf96037ab2c302d9a53b02d6bb5901c574ed018eabf8006b78f6003eff72
  | 6, 1 => 0x4d5dec7a4ca779074c9489424bfd62c24b3913aa4a333c074a01b9c949ba09514703269444c920dd4423140b43f8ea2f43a6caa64395a62a42d41ca4424de3404237222a41feab71413837723f489c8c3f42c3c53ee548563c8aaa903c5b84dd3c53a9203c0248953aff97a43aafd57338a85dd0382a0dcd342d89c934286b5a341cbca233718c353325d416325c177431e003cd31aaf89e316d2725315bd5182fd3b7ba2fc012bb2f1a319f2daafba72d68a1b32d1f47a02ccc5f692c2700862b5f38aa2b25566a2a9f743a2a3106a12a09a49229d169202962bd392960a5f52840dc9027d0f87a266bdb93266508a92608d283254e3a792526fa1d234f8f95
  | 6, 2 => 0x75290dc874c78d697365e8c9732019e472c78cea720f815e7173b3cc7077615b704bd784702fb7cb6e8022856e1547486dd44f166c838a096bce02586b6254716b04af5469a98eea6996e9b468950f95679f2a816752b6586592f3d66583514a6520373664b93d5c644317fe63c6bd5b63936d0162b8c65a623d5952620b3ac9620426c961a403eb612a777f601efbe55fa01e145f39771d5f0317bc5e5b86f75d2999235c2f44015b9179205b5504015b0c83de5aafe0595885fed5569f6aa755fbd4fb55aea50855a161535578f74a53450af6525affe051cd8b095113e0c55099441750647954503a4efb501ab9d14f43a5b64f104f8c4dff05f44db9f40f
  | 6, 3 => 0xb339bc51b26354dfb0a38abcabeeee27ab6a92caaace43ccaa1fc8eaa995d49aa8a72f4ea7c1b690a760bd07a6f1b850a6a55c53a5e545a9a4b2f2c6a3f42194a3ceddeba1f07cffa1e7604ba18bb9e89fc74fb09f1dc12b9f14a5c69eb910f69e38cc2a9de206579ddbc7849b9aabc29b9617859b0c674996c25a5f96b420e9914952e390c018a3901eccbd8fdceb5f8ef048f88e1733878df261328a3bb89d8a2670d18993e85b86e37c9186cc88f9858f456b849aeef481406693812a427180b2f1bc7f41e5127ed99e807ec4ad987e0055e37c9a34b37b2b75157ad3c34b79cbf61f7982a98e78c1ae277874337d782a76897821553577e6bea67591da80
  | 6, 4 => 0xfd6c0babfce6f5e7fc4e2889fa127979f9acb375f71c6de8f6a98e3bf3cf3bf6f1ce741bf1812a7ff0ef5021ef00b615eea4c8f2ee22d242ece6663ceafa0382ea5d4147e9eac672e9556d98e91e5d14e855daeee78f1320e75a43d6e6ccceffe4f39381e4270c09e22dd06cdcde42e6dc5660d3dc11d988d992db19d934f6c2d9160352d82b74c0d71d1e7bd6cdd60dd698ca13d4b37ed8d45e065bd452f8b0d40f5798d2e8a38bd225a7cbcd9a4616cc6cd801cc287336cbecfc64cae0d4f0c9d0ab52c90dfd0bc81bd598c7545290c4e9d543c10c230fbff809eebfb7cf8cbf605475bef05b2ebdca1042bb353b1cbabe9c12b926eb50b91903e3b41db1f9
  | 6, 5 => 0xff9679d1feb511ca
  | 7, 0 => 0xfc5955b0f5011c70f42507a0f32461b0f0e20c90eca37970db54d5d0d5c42390d1c33200ccc914b0baa8f740b1ef8020aa875eb0a85081d0a84e51b0a64c4540a1209220a03c11c09f4f9ff09bf90ec097c87ef094fd535094a892708bb5e7e08b50e01084a3628082e1d500828d4000814f86b079ca36f07957a0007690695075a7b7b07486867070f36df06d1bb8e05c3c61405853bd50540c17e052670a30515bdce04d9a7cf04d594b904c92b0603ef9c2203ba1a9f03b46897036691890357312f034dac9902c16a2d027cf6d4022465be022251ee021d802d019177430180de6101286530011e4e3900fa8a5300cd923700c4bf4d005e428a003f9ea0
  | 7, 1 => 0x21a7d7f721827631216f4bd12164bc74215e2b5e214176c7213a9a222135809d20e3dc9020d31aef20aa4fd620977adb20462c19202df6251ff7debd1fcf702f1fbbe1bc1f1830501ec56b851e8f61481e6e5aa31e5cfaeb1e594e301c76b0d91bc06e6c1b7366471b45eba31b393b941b32f9951b15b0e41acd65131abba8061ab02e991a9964fe1a7dd4c61a02e2f019a76b311982ce6b190c8b9e190b340f17e053c417b52ad317538c74173ad7de1729ac2716c4edca16bf331b16370e821631be441574a7ef152f85a0151432b314c4345c14a210c913f38f1312fd31381271c3a61263c7291185bfaa1166006511596ce11133c4c611226cd910cf8ab7
  | 7, 2 => 0x35a47e73350c99a4343855d73421a4aa33826f7d33300dcc32b59062326c5ac131f66ff931f4f8b53104990d30d7084c30258b1e2ff301122fa94cc12f7892502eff9d632e8755d02e6ccff22def82fb2dc38e182d2088012cb101c02c8b27a72c035dbc2baa81232b95b43d2b5d80d32b12df282a2a88522a0b9da82a0a18f02a06c5c129fc7cac29f24903298184da294aee912932995c28fc4246281f4cb02816e4aa270e2a5826e0d29326b74c1726a4e7a92609328125d578f925c544e825ab2862255bb9aa250fe31724ef768b24aa2ebb23ef806b23d93b7023b2ea5e235b47902355e464234f98d8230e3e0722b1cab422b0738f220eac6a2204d20a
  | 7, 3 => 0x4e30f31c4dc93b654db597db4d53c1564d00499b4bdfe6ef4bdb2a6a4bba141d4ba1f8894b41f65f4af077c54a82eae249952ad0497c0345494e91e2493422db492f3cdb46c0d2ec46bf85b846a2ef72465ee604463d4b0b462b06e846250c5345908d7f44f8bb1944567c6b43ba5cba435d496a431a8b9e42acec1e4271267741f02ca341db044941d70fd741c86f86411585493f9fbc0e3f07c4c93e42b90e3dc4261c3daa9fd33d8866ff3d5d7d3c3cc1bad43c86d2203bceea4c3bbc1ac53ae07a083acdbf9a39f766f73965b23c395f77a43931938938e3540138a7d1113877b22637fa6f0237a0ef24376ba5c4372bc76237058027362eec1a362d5bd2
  | 7, 4 => 0x67394b1a664d8b1d65d976a06516003b645e2444645c9ce16434c927620f648c61d3fd6361d04f26619a0309618a9a4f61830904615b59c460c3ab15605760096044be6e5fb888355f38a0545f34f3355ec2e61b5eae6f565e7c3e1d5e21578e5d68a6a85cc1f7da5cbbbd325bf676135bf1f12f5b6971c75afbd97b5aeac8f25adf56c05ac6ce4c5a5adfc55a25872f59f6695d597bfda758f1ba0a58375ac257e7d03d576d920356f29a6256a225f5567145a055e42c4655dc861455c39d8d5501d5bb5410abf6539c5e7d536597a452d822cd522a5e815224be66520720e851ece3305057ae63504c18ab4f9909744f8b9e8b4f8494114f5985384f0f43e8
  | 7, 5 => 0x826247e082372615820d193880d93d0180ce19388071ab8a8041b8bc802fe6f37fb0f2bf7f8fd15d7f7535a47f74dc2b7ee9228f7ed345817eb288987e39bb1e7e10c15e7ccc79347c820a7a7b0007fb7ab19bf27a8822bb7a47251e7848f5607811327f772f0c2b7700c38c7612315775e4377975de5ed47586e76a7578844e73ead53a73b5ca0b735fc0a473469db2732e05e47315b4757299b1f37269c29f70b34294706f9ba1705d4dd47054cce2702b0ab96f5ad9326e4e68a36c233abe6c18682d6bcc73d46b764dff6b4e35296b094eb26a9d43936a84ba6f6a50519369ebeaec69e093276987dcfe68a84e87688a023b6803f11167b3b3bd6759d579
  | 7, 6 => 0x9bde15109bb7a1bb9b8e0b029b72c6079b7063ed9b3b89b69af49c299ac07f9e9a5bff619a2e885999eab5e499b78c50995ebf77988b2fa9984db4589829103e97c311fa9780f26496e957c495c53baf956d8d52955f053194cbb0f09307e3d592fdbf1592660d1992519f67921003c591d6f0119103eaff90d9b65d90d34cc4906127278feed76e8f4a3bfd8e4f43cf8de6b8618dc9cd808d755fde8d591b738ce57a348cd383308cd1295a8c78fb818c200d098bcbe7638b2eb22f8ac01f208a4b54908a0ed3f489ac34ff8976fa3789244e11889493d587be5b03877a402187776ce38690b38c8653b3e285df4ce084dfc9f1849eb2bc83d603958306bcb5
  | 7, 7 => 0xb69a9cc1b65fb344b65cd396b63e1031b4a304a0b49cd0e3b40518cdb3b8418fb3a0276eb3484041b2f6f34ab2e48068b29cd91db28ff74db274fd1bb27030beb248e63cb17cafb6b0a2fc66b0a1c4abafeb629aaf863cfaaf6936f7af573875ae935fd8ad90a080ad6d2f0aad213598acd31599accb2861abdfc83aab747039aae93be8aa828938aa788931aa6935c1aa675951aa548de8a9f92596a8145feda80bcd60a6e6ced3a6de608ba678a189a6779109a63cbc7ca636c8d4a5f71d18a53ae4d2a53858f9a5027707a40f88a4a32972eaa27b71dea1fb1b28a181d8fda14f29529ee614929ea5f3af9e603bd39cfd4c629c8f7da99c8a06e69bea8912
  | 7, 8 => 0xda209b16d9a675f1d933821dd91c8635d7766eaed768c2edd6c141add683c65cd664a1ded5cfc34ad583c730d53e0a71d35a6579d2d2afb2d267bc40d12dd52fd103ce90d0d80ec5cf9ec0cfcf6b1ae5cef5f65dce1eb758cc8f09ddcc6fd463cc676860cb0463cfca736efeca36f72ec9a46dfec915ac57c8ec01ddc8757159c7e2fa7ac75a6015c70d4d10c6aa06a8c44e2c32c40713f4c3cb2545c2688d25c17debc3bffcd7e6becd91b6be34ad93bdd20644bdc5e361bd1f3493bd1bc6debb787576bb72ee24bb63aa89bab81c7eba7d9d98ba269edbba1418e2ba06908eb9e340a9b9c4ef69b96124ecb901198ab7c4fe39b757b192b70f8c91b6f161a3
  | 7, 9 => 0xff913315fe32e9eafd033507fc8b42a2fbea1beafb68ef24fac16430fac0379bfa75d93dfa5bee0cf9ae877af924592ef85a25f9f83ca292f81952adf7414fdef59f3c29f598b56cf4fd359cf2a8fe7af27d152af12597f0ef6272f1ef281c1fee6a175bee2aa494ecc71951ec4fcfcbec47182aec00b598ebcac7e6eba383cfeba3410eeb59dceaeb178b56e9fd9857e9cd24a8e9034601e891e1b4e63f39f3e59725fbe3ff960be35ec03be304881ee243e9cde1b555ede1a55b0fe1a08c2ee0b43c52e08f5981e025a2b6e0233c2cdf3896d7de478617de423849de3c9f28dd8d91a0dca48874db8f8c3edb72cb2fda7689d0da5a80b9da381c75da33ac4b
  | 8, 0 => 0x29b4e67428b524ff280a416127c86ce025d63f4c25998c78251dd74624e1973524bd5bfd2478b27c242c3cd824188f4424101054237879ae2342f58f22cc87d8201dca422017e1021eb12ddc1e32c8bd1e0b2c4c1e083b981b2a1b441b28d11a1a2beea61a0191af19f04e921986c9dc19617c1918fc9b9018b58a431814e4f417f1950f176cee1515777e8b149f3611149a304713e352511379cd9b12ab254910e8788e107e85240e4fb8b50e01e1400de931140d7fac5e0d3be56b0cffca580cd260b50c5fb4c20bb3c2ec0b7b83700a82176e08d6a123079868f007710613075fa7be0490464503eb217b020de1b8016dcc22014df15e011295f000c1da4c
  | 8, 1 => 0x55a30019549420bb53e07d865122e71350dcdb6f4fcb43744d5ee8f14bdba01e4ab0cd164a4f86e14a4bf2a349ca8b6549af714b49037f7548b8297248a138c246b914f545fbdd3f44e8257942e6806942e35aba42a55cae4279d60441a420be4112dc84410dc2ff41040b2840c5c8ed4058195240233f1b3ec290b83e9dade73e3190923daf50223d70ba303d1b38973cab3b713c7b23013c3cbf563bcf312b3b9177683b66303d37b3d72f37a253e135f247c4349c76be345b5df9338d78363316b08e31e3fe89317a79d331695f9d31608b22310c072830fae6fb30c4797b2f9dd7bd2ee6632b2ce5cc8a2b00ede02ab77d3a2a9d5e432a60d84a29d40014
  | 8, 2 => 0x8514c833848ab93c839a5b0b811e8cb6801d00d07f90ca977e54807f7df999f07dec1d2a7d458f287d20d78e7ceecddf7ce5377a7c7bb2c47c05a95d7b803d507a22df937954400979061ea478c9fc6c78bca701773e5d8b7415e352733dda0672b0652f725e3fe3723fed6571a56517719fd7cf70f3e5f9708e54b0705ab8816f4ece2e6e0f76f86cef759b6cd88bfd6a81586f670c5de2663728666568cfe16502caa06487373263b6c3346303779762cdb4356231f3bb61c86f0560fb2eb960a608e65fe79b045e833e705b945d275b010d7c5a53c1d35a30029159da9ec359d5f68759b785a359868d985950f1a6591d08e259122a2e5760eeba56e422a9
  | 8, 3 => 0xe2334baae0c0605dddb3ec0eddab8c32dd9e25c3dcf776f5dc0f25badb2b6a15da905ee0da7f783fd95d8adad92b03e7d154f218d019a6b1ce6ba23accf977facaad4a3ac6b6a2edc5c03c17c4c66b10c49d1bb3c476d9c7c3f62800c3e7cb06c2dc83ecc26484bcbb664d64ba0ef1d9b8f31f33b8e4649cb7b85af0b5374793b5303672b02493b6af1d0939ae5a6d11ade15bcfadbefac3acc67250aba741d7ab5c56b6a94f3c99a90f95a8a829402da70358c4a0f68528a0a4390a9f7dda0a9e1dad08972ac9ef95341da3950f3b3b94ca98ed9299023c90f3fe1890a871e58f8fdc3b8a225a3f89b8d58988daa72c888972e9888204a78684104385f0f54b
  | 8, 4 => 0xfa32c31bf9f8dd78f97eb853f949de1cf699840ff65c08bef566aea4f5081779f4babccef3e69ccbf3adec85f34467cff2a2f1a6f0764fc6eefcef24ebd223c1ea4bb160e9e891b9e7d3c92fe732a277e65f5231e5ccaf69e49f07f2e478f815
  | 9, 0 => 0xfd8c2e70f9034649e6e8fb92e49264a9e0009cf6d5e99f61c8e7d80abdf5ef6ab1eed1eca85a470997b38d5d807e4b48757b427b68906bd451bc40eb5152bc3539d9d4113939be7b388dcca5347272a92e27fb1720ead85206379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x790cea176e6539522c9e09f017f2fa340fb6dce8
  | 5, 0 => 0xe3627426e31a2c2ce3043256c7a9a214b8ab9b07b69a9cc1af6644b4a88565e1a83fbf43a72155eca30c06a8a2f45a3ba132b13c9f8c2c209c4a12bd9b333bb79afcec2696c25a5f924fafe390628ab790289b658c4cc901889d4adb87c05017838973f7831c17d97fbe7c327942946175be6a55710dd5366e1aecd766d39d1e63bd16de63936d015bcbf6eb5bc0a3c5550d12b254363aed4fd6031a4f3b2c964ebf735f4c5a3f85466ef980425a85aa3f5140fb3dc6756533e6e4ed2f331f1b234185c32006dd581ff0a9f01f5bf96e1e3828cc1d27ee861ce6ebae1c8cf5e80d807f7f0c57f5e80a9ef1d30a88be6b077f1a88038ad167002e9af60018678e
  | 5, 1 => 0xf67c67faf5b90998f5a2d630f026afb8ebfff478eaea7055ea5cfb7ee9f6eefee78f1320
  | 6, 0 => 0xe8efcd20e16854f0dd6a38b0d8bf13d0d7a700f0ce8527b0c282e8c0c1a3dce0beae6da0bd66ac60b98c1910b87d51a0b4f19e40b4d623a0ae849720a7c96330a717d7f0a14a52609e0f1b4093b235c08f8532d08f6b6b208e202da08cbc718082e1d5007fd564007ad4f6d07789b0d075c30150741edc8072bba6007263f2206e9f10506e8fef006d0e71605fa40bc057d35ce05790bee053582a704f4070a04e0638c04c17577048cbc7a048312b10467dc59046621660462fef60450ff1a02f26e8e02b3719f02814b5c02762dff0268af8c023907ba021ff36001fc201101cb08a4017687300165b932015532f201255e5d010c5476005e020f0042f6c2
  | 6, 1 => 0x1b91ac651b7fd3751b4516201b037ccd1adcd8d11a9abb661a93021e1a69b02819fe2d7f198e9a2319832bf4191fd4f219176ee218da0e4b18c847d918a7e68718a71595189efc1917f8842c17f1950f1796b48d177893041774a85117289db61700ac3816fe0a3516ec39ca16d1ef22167efe3a167ae44c16726fe71662a883162ef5cf160ebf3315eae28315ca4e3915a1c8361583db85155da9fc14a3e79d13d8c01b134d201b1327a1c1130e69e612f9115e1294de57126584c71210994611f29f1011b83e3f1192263d11596ce11139e6d4112f1b9f10ecc8a410e472f810a861381098a7cd107688a4104682100fc5955b0eca42ec0eaec2df0ea0e701
  | 6, 2 => 0x2cb591db2cb157aa2c3bd66e2b8d78de2afe50902af8c5f82a88e13f2a43e47b2a17a3aa2a08fc5929f460fb296926d22969187d29559eff293d0f9b29276f962923667229025fda2897e06d2890b5a628071a9427ed641e27cf2776279df2ff26d1535326b94f8f2682d2072646a7832641094624ead6372451a9c4240c4e3723fa6e1923ebbb2123d69e8023933426233c07c2230dd85922ef7120224b58fa21f0e90821cf1fb121605da721161fa320ef9e832056e54e2014cc162006dd581ff872341ff0a9f01fe2dda71fc970771f9c900d1f4717621ef2f00f1e8616291e603ef41e19cf361e0b2c4c1da6a8be1d13819b1d1229c61c79ce551c03c01a
  | 6, 3 => 0x40b75d60409757de404932c3400103023fc758cb3f99cc7a3f58bcbc3f5011fe3ed254ee3ed0cac43ec7bffe3de7e5c53ddb6b3e3d889e0b3d3b50893c8036833c6ea0fb3c2676863bc894ff3b3aabe03aea6f273ae84a7039cdfc0239bc45f7399581d7396ad6b2389d252437b9a0f537a0bafc3774068e3722403a37221a9036bd13eb3584f09d35230e8e3446e9e234448cf733c3c057329bb52b326c5ac13260a057324fe07c31f07e663119762b30fa9846309ebd41309a5603300656d72ffe5a362fab833e2f9dd7bd2ee9b9092ec4566e2e7d44122e42947b2e3ef6c82dfe9a9c2de487932db0c3c02d84006a2d364e202d2595362d167aa72cdd03a7
  | 6, 4 => 0x541d8d6b53e5559e5365248f530d0e0d52bd4a0e5205081751fae19a51e93d6b519de07650d3060b4fb0a65d4ede21ea4ed018a14ec8e48c4eb938664ea8cdb84e93576f4e48873b4d60649f4d28d0804d139e1d4cd0dbbc4caab1da4ca926d94ca061444c9a98b94c65a18a4c50c5424c16a2b64c0ec4694bdefb0c4b84295d4b6df2464ac06f234a74c1e14a32fa4c4a2de5e84a262bba4977c22a48e02c8647e6a8ea47c8373b4775729f46f7353f46a8a195463d4b0b463521b54627d978461ee60a45b407c445b363b745839415456c30f44449699e4349841d4300d98042ee3b0a429d0d8041a428b541691f7b411d21b9410d4c9340ec219240ce8d54
  | 6, 5 => 0x635d0b1162bb289462b0c54062a933f562a2edff6287bbc8627c0060624e090c623ce7946230801d6218a0c4620f648c620065f361d04f2660c59f08609904d4600499c45fe07c7e5f2b84b65f25b0875ee5206d5e8cf7525e833e705e1bb6e65dff827b5db13eae5d6499be5d5f6dce5ca9eb345c9954715c8f9cb85c864f945b88e68e5b6e7a6b5b6c5e395b5a68e55adff7df5a6c1f025a32dadc59ff84f759f0c21059de2cab597590c0593814bd59122a2e588c485b58809f1e587716b8580f113b57da060c57d1ccbd576e53a7573b6ba456e422a956e33f3256e173cb5666c2bc5648edaa561334e6560a992255b061d4555aaf44553a31375420f487
  | 6, 6 => 0x770a626a764b6fb87610029176030b2476026c80757a47a07521c80f74bc730f73700724733a04347333a9ad7299b1f372748c7d71a8e27571930c42714d8b237115cd0471109918710e09ed702fc774701d9c927009ff676fdb42fe6fd587796f232f4e6f1da0ba6f0ab0776edf3eab6e97b5c16d84c70d6cc9c7486c93660f6b7ebfb76b64a6216b26c8146ae0a5a46ad72b3a6aa92cde6a5b82656a3a65e36a2ab1926a17c25f69a33144699f81ba693d752869330207686cfe5767e9578867b8de7867aca72066dcbd536693cdfc66771064663a0dc966070a7e65ce8528655e442864919a82647cb987647aac1b63d54461639c660e637e30fb63685355
  | 6, 7 => 0x89d713268976fa378931148b87eb29d687776ce3876d943787431bf28690b38c8688fac08610e24185fa893785df4ce085a37e458560f4a5850cd3db8508773484fc2e8684be9c528448d2438405367b83b3c823839f17b1838388ff83712703835ac140827087fe825ffe2a825b41da8199b0b88167e3ad815b74b7814e587d8128399080ca959a80a8e0c27fd8b3897f92af497f3be4eb7f2d6d327dfd6acf7d8d288b7cb7f7ee7bf245ba7bf190d97bedd7d57b41dd7a7b0b76aa7ab19bf27a9f854b7a8822bb79f7c8c27994398e798a42ff7987aed2791d951e7913d5f578b79db2789d9e04786baacb783deb0477c2fb7d77be8223778cd7ee77645016
  | 6, 8 => 0x9ee9a5049ecb139a9ec99e319e219f0a9ddb184b9dd5ad319dd031f39db031d79d62ac309ce14f3e9cbc87f09c9c20f29c692db69c2b4aad9c246eb59c1890579bb12b619b822a529b50daa29abfc0b79a235d0f99bb74e0992991c498cfc64e98805f0b9810b68e97f84c5e97a05b2f96f3471196b1387b95c0a680953633a2947ff10894587fc0944ae5d993ffe6e4934612a89330e3af92c6d2af9293db3792610ce891bfea469112bc04902efcbb902a21d58f9f6e9c8f9016408f8e6a5c8ed2309e8e3ee8838e37eded8de7db8f8de6b8618da3ac708d9608358d5e85c38d5a854b8d5335328d08935e8d07d0598c450f348b9147a98b717f818b6118fe
  | 6, 9 => 0xb9096d76b8989ab5b7f2880fb7bec0f1b76ecb46b6d2594ab69a9cc1b69085f3b6868998b5ff7aa8b47f8750b46418b5b45704d1b44fdee1b3c26a0ab34b187bb2ac13deb146f71cb11f98b6b11e7cc6b0347324afd35fbcafac159caf7776c0af6858a2af41ac27aef557a1adbefac3ac61304daaa948b3a9d3ab56a96a46a7a94f3c99a8c066d8a8665256a7f45d97a757098ba6b1d8aca62f1293a628a1f8a5d3b366a5c14a68a5a0e847a4e7d333a4da7295a49cdb33a48fb176a48d4081a40bb983a32972eaa3214619a2f45a3ba2efcdc7a2da32d6a286addca2421a82a1b442ffa1a84cb2a174b36da16f4433a0343ce59ff3109e9fac76a99f47a5ec
  | 6, 10 => 0xd4d6d228d45e2c14d43a83c4d31cf7b1d2a4f8bfd2890f36d286d87fd25582a2d18f8357d155d542d11071d9d078f844d017126ecfe4ef5bcfb95efdcf9ec0cfcf9691c7cf4ede12cf4ce4bdcf445e0bceff9811cee45056ce2d0c9fcdae5d63cd2acfa4cd18ecafcc5a1a2dcbd51ae6cbacfdd6ca8f701cc9940982c85ec5dfc825180cc57ee7e6c55046eac4c6c590c4bc05a9c49d1bb3c4699903c3cb2545c37f6f54c20130edc1d386dbc14ec3cfc0c9a994c00226d7bffcd7e6bfe3cf7cbfacbf42bed694f1be64e96ebe523d21be4c0667bd6b3d02bd166e92bc149ccfbbe554d9bb72ee24bb0b7e19ba92f408ba346b14b9e340a9b9bd050ab9a7534c
  | 6, 11 => 0xf4d7accdf3685644f365683df325a104f2bcb987f2ab8c90f23cbc05f187ffd4f14e3aedf12597f0f0d89bcaefe97aa5efd9c1f3ef339416eee558d3ee2f6e47eded4442eda4312eed984436ecd6cf4dec00b598ebd2ea55ea68b9b7ea59b696ea54da21ea4bb160e96ee5c5e90fe94ae8a1f0f1e7c2047be7a058abe73a7b43e6f678dce6927b03e5ec9266e5bb4803e49f07f2e3fe9d44e3bad704e3b51a1ae33e8f49e32b3293e2334baae21f2ad3e1a01e79df3896d7de6a48b2de6a24abde2633c4dd91e5dbdc8815badc1ae18fdb36ee7ddb1c8a2bdaf299f4dac6207dda5a80b9d933821dd7dfcd9ed7a5ad86d7766eaed6bd1b47d62ba03ed5216292
  | 6, 12 => 0xfe8dae0bfe7911adfe32e9eafdb32a5bfd7c6821fcbffbfbfc632897fbec8b25fbea1beafac175e4fa32c31bf9c69f3bf9bc3dc7f98050eaf949de1cf8c9060cf829674af81952adf61c4b57f5c1e1c3f52ff459
  | 7, 0 => 0x5cf995405c22fbf05b5e262056bd0ae05655df1055e558a0549261e054311630525d63904ec71b504e0170b045b3910045a842d044db8fc04209b0f041ede57041bfdb903da275703d8b91e03c8954203c8270d039c5ba7038c74e80387450d038261c4033821f8032b33c20316db8302e8104d02e0f54202c3ce0402acf96f02abbfb5029f974b0293f7130289a98a02513c01023161f70230504202284615021d153e020f110601fd0fc801c0569e01b4dec70165b19b01520093011b2e9a01142ac9010c547600f778c700d9c0a700bb700000b1157500ae0ec500a45c6800a41fd500a04d52008aaa9c007a2d7a006a3716005fb86700130228000f9306
  | 7, 1 => 0xb4c88ab0b3f6d760af0eee40ae2ae170ae251090ad48c120ac51be10aaff57d0a9ed4180a9945ab0a83d80a0a4ea2fe0a320d520a2c4c190a249ee909f96c0a09f060cc09de831f09cd447d09b959eb09a623b509610c8a09305aef09222ad80918aede0915318a0910556d08f7354708e0265b08d6a12308cfb2fb08a871ba08a6820308a340c70885d2af086b2aeb085e5c6e0849e77f083ccb4507d9eea907a7e0220792bf0f07927d5d078e018307789b0d076e0d5307596bb607528419074ceab70737315d0716d48806cebb3e06c217f506bb0b0606b1cff9063a2dbc063794930630dcba0618c06d06025e5705f5be6805f51d7205d1600005d0a906
  | 7, 2 => 0x11f0daeb11dd088d11d1b42311be5bf1118d9d58118207461153d7dd114f1f10114c1776111ba3b61110679a10e3bc9a10b5868c10a68b2b1099e561108f578510858c86107e8524106b9ded106984cf10574691101061c20fcc64000fc7fe810fb7a5f30fb75be50f8420790f5d74390f4f8a680f4c6ccd0f3d26b50f3011120f2529e10f0da6cb0f0a67c00f030afb0ef476040eebeabb0edcaf3c0e00e0d10df008fc0def4fff0de116c00dd10ae20d9fd3b80d85dfb30d65140a0d5c5ad20d4c222c0d3231bc0d1c67af0cfce2080ce0beb10cdbaf320ccdb1000c7e17480c5c6a6e0c5a38b00be5653c0bbac58a0ba6f52d0b87d51a0b7b83700b56c195
  | 7, 3 => 0x1900f4e218f37db318d6b89b18b58a4318a37e3918a321e618a1486e1866c46f186538db1814826d1808da5c17fece1817f1950f17ef31a317d729ca17d19f6d17ab6bde17a35d2c179630f7177a2b3917783c41176f46e0175e44311753fd66171ca52716f3934c16b1fab31643fc6815c280ac15baa95615a6191615777e8b15691a611547f0f5153572be151b809814df5a2a1497a0d41491ceae1487d7041486e5fe1483bf891474bcf814554740140f0ed414070c501404a65f13f42dfe13d2321913cbdd4713a2d1b9138b9a46138782c11384ebaf137040d3136c60a613664992131eb463131112d21306f9e112bb919d12ab25491294fbe91208506d
  | 7, 4 => 0x1f71607f1f6dcaa01f63ae731f495a881f348b391f2e66891f2b78961f02608b1eea4e561ecbb44b1ec7a1a01eb2179d1ea79a7d1e7a41f41e4d8a5f1e4048521e3d05f71e3c803b1e2b9d371e1328961e0b2c4c1d9bdb111d6d7ce81d0e58a51d0521461cd218e71ca03cba1c9f5db51c883e611c58bab31c4b55811c316b7a1c1dc6aa1c1aa4551c0fb0121c00901a1bfd37611bf7370e1bae6b9f1ba41ba31ba28b671b7991681b5d9b5a1b2a1b441ad026831abbba6c1aa9bdb01a87a70a1a35ec3819f0a82819e1a88d19dc92f019ce97dc19b4563819a76059199f1c90199eaec5197f0cec197e77a6197224aa19634af1194f18541941ad841938e038
  | 7, 5 => 0x271ad9002719dca52704e87526d05f3326b6582226909b30268f07af265030c8264b3df825eb9a4f25e1bbde25c85cbf256f0e86255faa3e2545ce9924ff368c24fa469324ec22c5249ea49f2493d931248e36cc2472d4ab245b5f7323d803b723b3ad88239384cb2374e50d2365b95b2361622e233c44a222f1550922af984622692853225d68a0224d26ce22478b58223af704222b775821e3414b21d0b7e821a11ebf218dcc5e2180c454214c90d2214878cf213f749820ead85220e9bdc020e0c94b20c4f18c20bfe89020af5545208d84d42083e7a920788fb420766940206b951b2048adbe2017e102200a3f651feb458a1fafd28b1f8c092d1f86c7e4
  | 7, 6 => 0x2d831a542d82eccc2d7e94e42d785b7b2d52b2712cb27ed02c9a07cd2c874e752c4f41e72c3bd66e2c354b052c252c3e2bbcb1c92bb60f652baaf0ff2ba5d77a2b9e69762b8dea7b2b87033b2b7c0ac72b65d1bc2b5cfda82b391ff22b34244c2b2872b12b1a89b62ae6c01d2ae0a1192ac965be2ac931462aaeae8e2a9d5e432a7f90e12a64694329e4b49c29c2d55b295f4dc3295aa5332935c26229306c52291b364b29089d5128c9a50d28c009ae28b6fa4028a950f928a3b2cb28a122fd287b48c8285487992826282d28166d1d27f3d4df27d9411427d2c4ae27b1c6ed27aa0d3f279a664827928d5d278ed9b7276af2d4274ffa9b274e7a76272c32d7
  | 7, 7 => 0x327c69313269cf10325478cc323bae203232d0b932283a813226b55131e092cf31d1f60531cb7b3f31c0483031b7b78c31a934b731a2e442319cead63186f4c63180aa8e31771de2315129703127fb6c310c072830fd9efa30bceea930bbfefc30a1c5fb309906273055364d30503a85302d3944302b167630267147301ac193300fa3003001bbfd2ffdcc772fd5cb5c2fd19ea32fccbbd22fc1e0a32fb933452fb4d98b2fa04a6e2f9dd7bd2f8039f42f548be82f25fe9b2ee50d122ebaba3a2ea80e0c2e8395232e73c2e22e636ca92e471dae2e4204292e3f130a2e27fb172defea562dc9482b2dba2c492da9671b2da4e62d2d9fb6e72d8f2c692d851924
  | 7, 8 => 0x390fe14838dd9cc338d6f24038a50ce63896cecd388dcca5388a258f387b6448386da15a385c957438449b1137c58d0e37bb321a377b9f8e3773282c376ffdc33768246a3740730d36fecc8f36fda6d136b70fe636913fdd3687d3b036813e753673b499366df3673618f9aa3609998635ea5c8235d7d60235a5f2f135996528358b069a357ce88035697b0a35688f2835598b99351f056b34fc381934f86370349c76be3473a707347272a934629fe0345f28603454039b344342de3425b6b834155082340ba61e33ed561f33ecd74a33ea0b9333c019b53384ef8d33847d6033715c58336a75d5335fc523335176c432df3c4332b1746032a15e1b3291bf37
  | 7, 9 => 0x3edd061a3ecf11013ec8a8c23e9cc2983e96e5213e87ed513e7fe5683e74f88c3e4ab5693e4a940c3e4298143e3e103c3e38c9353e353b343e3190923e2daad23dd8c6a23da14df23d8cbf693d721bb83d4d6f4e3d25e73f3cff849e3cfeadfd3cf5d2973cc40c273cae62c13cad51bc3cacf2c93c789d183c4a06d03beb32d23bdc027c3bd152e83ba658743b9802db3b74efea3b732c4f3b4cf73e3b2c4edc3afe7a473aabe0593a85f4823a806bd23a7d97693a6357ef3a59baf43a57c02f3a351e7a3a102d6f3a05ba6d39d9d41139b78ae039b2781b399ca1613993994639856ee63978c9ce39726dca39725d0d39443e613939e7cc3939be7b392bae56
  | 7, 10 => 0x45888ce345672f94455e04c3454ce68c452446c444fe3b4944f997af44f6175b44e2ab7344c8170c44adab124497e8a6448907254484312e44809b4a444ed271443496bf442bd06c442b1c0443e6ca3f43e1ced543d83f5843aa3ea943aa0fef4396e01d4394678e438f98524385de3242e6806942dac2c042ba56fe42a8875f424f224242390775422a3619421d704741c92b6a41b873c84138a0094122dddc411e2251410dc2ff40c9bea240b3acb94099671a408270da4066bafa404d65ab4045230a40138a8d40128c523ff940e03ff34fdf3ff2db793fc213ee3fbce55c3fae72df3f67db0c3f352b7e3f31e2a93f0fd2ab3f002e833eef05493eea1cbf
  | 7, 11 => 0x4d4b09824d3faec24d3bccb74d1b339d4cfdd7984cbb140a4c70030f4c6083804c4cd8a64c3dc2ad4c36f2d54c317a2e4bc78a2c4b41bec04b40e8334b2bb6904ad59c3c4ad51c494aaf1ed44a6578254a48585c4a4620694a459a1e4a37f1dc4a309dee49ea061b49e13ebb49cb09b749a85d6f49937817497418e449540a7f48f0064648caeb5f48c89e5148c74cea48c1f9a348bd04fe48b04f1448a59211487f1555486e34074862609b483f57ee480b3c7847c8373b476443bb47540359470aa45446d0bc0b46b914f5465633a246466b584643b872462c71a246287e6c4614153745d70f9f45d4f4df45c88f6145bfa83a45b4a58f4597d8a84588961d
  | 7, 12 => 0x53e1618753e07d8653c21278539fc97d537b357c536b69905359e03453520a245332c37b53226eff5318ca8f529d110b529923c852829505527900f95261782952606bad523ab863522ca1245226fa895213f08251e27f6f51bc40eb51a3bda1517efcf651663ce7515b55fd515778a65154323b5152bc3551368d9950f1b88d50cf3ce15082696e507a085d505fb7a6504c81765044ee1d502359955000e45c4fd38ae24fb6c5ca4fb0a65d4faa583f4f9b74ba4f5476094f51cbd34f1f6ada4f145b194f13db7d4effa2ab4efac6a64ebf294e4e72ee424e53bffc4e02c3b34de870a04dd23c5c4dc417684dc3c8a94d6d18eb4d68d33e4d67ce9a4d4b1709
  | 7, 13 => 0x5af822165abe50655abd7ff15ab64f105a827d4f5a677d7e5a3002915a2d49125a0ccd2759f0ba2659ee1aa059c8cf2059c2b41d59b137c559b013e959aef88b599a0f77598c295a5972d63b5961b75458f584cc58ef492558b5df25586f0e4c5853dd41583b91dc583aa1e65826a7b757f6798d57f2228157cb02fc57bb70b25770a0785728f32d571e546556fecba256e81d8b5692c9c1568f65af56642966565b9a315650c0c75632d0d356307788562d2243560b85c555f33a1155e17de2558034505573525155711f9d556b7440556388f255556c7654f1f92a54eb500e54d3275b54b0226254876a9a543b471054288f3154263562541ba87a53e8214e
  | 7, 14 => 0x620bbad761f2631761ecac6261c4a2f661a8d11a618d8b5e61698e566161cfe46153c99460f9a05660d7172e60c8f88260937d13608f9fc260721b306071090860658b226051d4bf602db5a55fff0ed95fe4a6595fc392f65fabe3a65f64e8215f5663135f49b9a65f36156c5ee7a6795ecba9675eb2743b5e488e1d5e3c9a135e322ec55e08bc3e5ded19a75de70f9e5dd5ee815db7feea5db054655d5f6dce5d57f8fe5d4879aa5d466c835d38728f5d301c7e5d1a3b715d06b39e5cd884355c9d2ee85c71d2d45c6eff7f5c09875d5bf0bba25be870625be7a1df5be5380a5bb82f335b9987c25b945d275b80d3265b606b6c5b52fb1e5b18e2905b113d47
  | 7, 15 => 0x6995935c69859c63693b807769371e0d6919ce1d68ec94fa68e39d4568ad254768ad14786891ae6b68906bd468475fdf680cf5c567e0104067cdae5667686232672e5f96672005a26718af8c6717ec9666e0d9a266c4963166acc90166888133667995aa66531bc1664cc9ca6605d54066009b5065fe3d9665d6ab2a65b7184f65a04a24657c2cc26567460b6560d87f655c9850654a80f3652528ee6516ea3e6512d54d64fd563564da66e7647e610c64619bf4645c0523645868aa644a63586443357b63ec5484639e7987636c5c04636210e76317f34262f8a40862ee016e62ea13fc62bf301362bc4a6662894dd162276e4662231e9a621c2bac621702b0
  | 7, 16 => 0x71536bb070f5dbfb70bc80a770ac7779709c93377084f169705cc755701c859e6fae96e06fa68c616f8fac726f76106d6f6ceca36f5b71776f5099bd6f4f4a856f4e85816f3ca2a36f24ac796f1f82ce6ef8f1406eeb66f16eeb23946ec98f7d6ebd808e6e6e20646e3e1b486df513e36dd65c726dcbc3fc6dcb0d2d6d62b2fa6d53cc096d5141fa6d014d2c6cefb52f6cd240a96cc50bc16c66dffa6c65aa986c59726f6c4cc27d6c358fb16c2dfe156c1d9f546b9f40ee6b88c1a96b2ddb1a6b2c6c8a6b23a1446af3c6c16ad983a46ad20f3a6ab65bef6ab5154b6aab816a6aaa59d26aa7eca66a35b2da6a28df1269fb7d2969f3ec3e69c1b81c699b0e9a
  | 7, 17 => 0x79080dca78c9fc6c78a2755d785ac62d77fcc64577f411ab77e6492f77e15e9f77d2b36577bb80ea77b7cd5b77b191337799c31a777eaf8277757fd077475e68773580f976edc17876ed16b376bc8ba176bb819476a698b67665b5c67645820e76386188761fbe0c75f3086a75b6637475b388a275a8b81d7592244e75859221757b427b7533a79b74f1c72474e94c1174be61327450ea047449cff37400d19373fb28e373f936e973ebf43773dade8773d981e473d146de73b8a33b73846ad473826f8173811ae573786d6a736faf3b7360188e733dda06733222967309947672c602c072c58df872b0652f7283698d7273dc3b726d728b71da7a6e71848e45
  | 7, 18 => 0x7fa99b9f7f9e533e7f9c93f27f90ca977f8378b97f67de9a7f353dfc7eec3d0e7ecaac9d7ea42c0b7e91b32b7e6539b47e14f8d07e04d18d7df999f07df9254e7dd7c4dd7dc6406f7d8be64a7d8babc37d67f4ad7d65c4db7d531de37d2bd44e7d0870d37cbf17fb7cb5f76c7c84e8077c80a6107c7532e07c5a4b2d7c34f9187bde762b7bb5b45e7b3734a07b2576ce7b1ce39f7b1297617b096ce47b0329397af2846f7af0e0e87ae474c57add7ebb7ad7076c7aa5d2e57aa039ff7a9b61967a5d3b0b7a541a4d7a49e0047a46de687a3fbfe07a2c43267a2144d67a058b7479fd0ceb79ec23d379ce9be6799c06be7988948e797129317954400979348c4b
  | 7, 19 => 0x87ce407487a0fe2c879aa1978701496186faa68e86ede72a86a79cfe8698729f867b81e98669de95863ecae485e77b2f85e46d0f85d6779385b0e42d859b5c3e858f1477857a0b5b851738498505b15084ef2ca084d688f784d05dcc84c3f6cd84a3d5d88454fbe9843b20bd842a394684227b4d840fc5a1840647a183f05c1783e778cd83d9a80483be9ee783a313f3839f9e78832617ff8318bfd1830952e782cdfaaa82bd57ca82918b378280f21582769a26825ffe2a8238acfd82206a2a8208c27f820391a98202398e81dc1b0681bbf0368149213580e4f10a80d90ef380d6812080ca0bdc80c5b52e809785c58086a14d807e4b488078d00a7fdcdc26
  | 7, 20 => 0x906923d8905d0c8d9041c483901fce008fbe14da8fa448e18f9acd408f49aa438f46e4898f2312a48f1c4fb78f0bc9108eb0256a8e82fd0e8e822aaf8e37eded8e336ab88e24036f8e1631b88dec70bd8de41fc28dd87eeb8dd70b388db5be488dae9ed48da73fa48d3d7b4d8cfaab1f8ce44b8e8c91e9898c6253df8c3d5cfa8c282b578c1f48968bc8bdfb8bc345098bbbce448b9836e58b66b5888b3f71e28b37070b8ab9f99a8ab8d1698a94221d8a507f468a4c98538a3325278a2a39a989ed0fb089c6273089c086078986bd1c896a4d968968c0c1893faf3c8938ae038922ea2488c1b62c88aac8fb887e6a60887d94638859403b87f7207c87d91ca5
  | 7, 21 => 0x9a6d42ff9a3791019a23e6689a1e947b9a09516f99c80ab299b00d8b999caa8599971e03994ef494994eac029944fa879927f51c99249078990ccead98f2818c98dd581898869346987c034698570f3e981fbf7f97fdb5f697d3cad397b750f897b38d5d97aaf5c7979e5bba9793c34c973c9278972f459a96f3123496837dc396716724965a489495f0c3de95ee6df195df9cd995cc8ee4959e34a1951b8b3294fdb3fa94a744ee94949d40946c27599468e2d79422f0c1941f11b793e7511493bd061093a9645593a81baa938df7cc93893a0a92e6346692168f8a91c7b7a6917e9658912b4be89118096b90d7c9ca9096a62290967db19088d4c990838e11
  | 7, 22 => 0xa3119abea2cfd0a7a2adfe94a2a96024a2a16cfda26c61cea26b88bda252299da248ca60a2196e96a175bd3ba167158ba1617d56a14fbc08a14e0546a14d24f2a0f68228a0cbf81ba0b90b39a09e65d6a093d2a5a0523db09feed5859fcf5c0e9fcbfc709fb8f50f9f96594f9f75bedb9f6392ea9f18e6199eff0a869ef459dd9e9a044a9e6a67b79ddf6a519dd5ad319dc48d049dc061ea9d8ffe409d27f0a19d0011689cfd31fb9cebf0bc9ce5bc059ce416a69cb190d59c8e39ce9c40ae4c9c32d6ed9c246eb59c18a2e59c0f3d129bbe73419b8eae3b9b1acc019afc14f79af33bed9aeaa0c49ad5db599ad25aad9acfd83e9ab73be99ab595959a765668
  | 7, 23 => 0xabca0e88abbba034aba47eaeaae8e0e1aae1afd5aa788568aa291381a9ed85a8a9eae9cea9c11730a9be72cba9a044d4a9811645a9619dfca94f3c99a90f95a8a90956eda9076dbca8c795d1a8acc35ea89a8e8ea85a4709a82e8153a7ec37ada7d34bc2a7bca7b8a7610cbca75b47c8a7189246a6fc92cda6f04a4ea6d73421a6bfd9d8a6a9e8f7a69bfac8a695c93fa694c0b8a68a3346a67eb7eba6336a6ca613e802a5fe61dfa5d57faca5a6a11fa5a0e847a530d18ea501b807a4ec5424a4eaf29aa4bf1e8ca4bdf210a4b69fdba4931fa6a490d685a47c058ca429b105a40562e7a3e59097a3e3e16ca3cd363fa37b5655a35911ada3500a36a33de18e
  | 7, 24 => 0xb5374793b511673cb50c8956b4a6ca85b447a7a8b4412539b42c30ebb3eae417b3dc2a8ab3a4b9bcb3a11f75b3768a53b36d9e99b2fb0f8db2f4b8e8b2f024d0b2e8d5f8b2de81d1b2d3dd7cb2a9a335b1eed1ecb1ae7f6eb14eb768b140f2d6b11c0c30b1198946b1005f49b0dd1a1ab0c769f1b0b7f1f8b067f033b0354eefb0322271af6858a2af35b6a4af2bedffaef68793aef50097aeef5f49aedbd6e6aea6e28eae7fdf81ae5b68c1ae5a6d11ae556299adc5be76adc1b947adc01df1adbefac3ada76787ad7f7afbad0c1329acf617d4acdb21abacd738f2acbdedd1aca7dddcac90a11fac8d7fadac68b251ac4b9a1cac48ac15ac376032abe24362
  | 7, 25 => 0xbe0ffa32bdfa12f1bdf5ef6abdf5c11ebdf52dcbbdeee2fbbde15690bd39449fbd3048ffbd21eac9bd0b1536bd00bea1bced723fbcdf3112bcdaa8efbcaf334fbc904df6bc570e35bc191cc2bbed0693bbb15464bba768f7bb892fe7bb759a48bb664d64bb4bf364baee472aba5a4142ba4490e9ba2db924ba194a24ba0192a8b9ed2f65b9ce0f06b95b88d2b92736f6b903b6b5b8f1fb70b8bf67a7b8b20691b89902a2b8913e5fb861733cb81f6c9eb807db38b7f662f5b7e54c89b7c92192b7918c75b78d6302b7692a25b750e768b6e8cd53b695a470b61770a3b5e96c33b5c43582b5b2c936b58d5068b5894770b55941f1b5579e1cb5424c8eb53ad6e5
  | 7, 26 => 0xca27bc9ac9ec8febc9ea8c69c9b7c160c9ade8ddc99afc48c98438f7c94b6f71c940621dc9402610c8e7d80ac8363a3ec7de8039c7dcb888c7c4a00ac7ad12f3c7a2a315c78f8b70c77dfdefc75e376dc74e7c76c6e2e00bc6e14902c6b6a2edc6a6c1e6c67f750ac670d543c621f92bc5f46d07c5f3d9bec5cd50ecc5bdc6f9c587f044c528735bc51c52f1c4c6c590c4b88c1ac4876459c446ad1ec41624cbc3e7cb06c39451a0c38dfffec37d658ac2b27538c283453dc266d0c2c24ccfd2c218a599c1fbe081c1def2d7c1dab5f3c1d5b07cc18e2560c18c8561c137e648c0acac2ac071e9e0c0034fdcbfe7a643bf8402cfbf425c48bed8d792be893342
  | 7, 27 => 0xd453d674d4324abdd4258780d41e8538d3d23e69d3833cc9d33e5ab0d31cf7b1d300f093d2caaf44d2adaa96d28c2cbad201bb64d1f22779d1d3491cd1cab6f2d19afc7ed18f8357d17a51b4d154f218d125fd31d113c0cfd0c62f5dd0bd5719d0aa3c19d0a75c54d0a39192d064c3e4d02f3625d008f837cff85103cfa2a5a3cf92e2becf78d0e7cf59e713ceff9811cef4cfa6ceddc325ce7a99cace594cf7cde2fdb2cdbd9ad1cd9e00d8cd74a52ecd64ec68cd58b962cd53d49fccf977facce8a506ccac9c13cc89f666cc7206ddcc4e9a7ccbebd04ccbda1862cbaab100cafa48ebcad2ce8fcad266edcaa15cabca9792e0ca89fa55ca653588ca2bb81f
  | 7, 28 => 0xdeef1d3ddecb4afdde944f64de69b789de182220dddb586fddb4281ddd854292dd3b0621dd2a6be1dcf776f5dc9f664adc519506dbfc1403dbc71cd4db689cc1db40944edaef1af3daad9165da9bac46da905ee0da7f783fda4f1feada4c4743da2b003bda03399bd97f95aed9719bbad9636244d92409d4d91c3446d8f37adfd8cb8ae6d89694fdd87e4367d82f1f87d80fc68ad7c5fb78d7ba411dd7b493bbd77ff28ad7115c3ed6c9e4bed69d8361d69103acd67068fdd66308d1d65e5c37d637c27bd5f0b210d5e99f61d5d4a9e8d5c621c1d5bfe599d5b1c54fd5a970d8d569791cd565579ed5634330d546f2dbd530efafd512ce83d4c3dc9ed466e3a1
  | 7, 29 => 0xec1b277bebe7c00beb713981eb0ebcaaea9240caea493e74e98e7282e96c4be4e9473f2ce93fa7f5e919e897e8d71d66e8d0efdae82373b6e81bd753e7e06c78e7b9fba8e76ba48fe7670445e7653356e732a277e72d1ea2e6e8fb92e6b2f97de67e1f46e6321db9e5ccaf69e5aca22ae574b030e535ef37e51d376be4cad796e4b95241e49f07f2e49264a9e490f1f3e4717e4ee42fa737e416cccee3cdc539e3a6ecd4e3a1bae8e39049e8e3702c07e3252c5ae240573ce2363d03e1b6dc27e1adf2dee157723de131988ae108b230e105e2abe0f41d39e0f2fac4e0c4b9a0e09e1d00e091b6e1e068b727e0640388e0009cf6dff8368adfdbd97bdfd732d0
  | 7, 30 => 0xf7d1e564f70e8561f6f9836ff68cd995f67f0c59f6707cd7f61397ebf5c1e1c3f581b33af53cb9fef514bac2f50cc7bcf4b58167f47c268df4775148f45e3484f45771e4f3467201f2ebbb61f2d068d0f2ce8709f29b5da1f2336e45f215fe0df215052ff1fb6298f1f62432f1dd7baaf1a55ae8f198a6b0f1312293f1240659f0e663d3f07961e7f0755756f06555eef042e70df01ebe1befdcd75cefc6617befa057c3ef7b55b3ef66150eef49b4d8eebedbcceebc92b8ee683475ee2eb683ee09cbaeee0466a5edfbb6caedcd4bb8edc71134edbdb770edb7ab4ceda4312eed0bb976ecf84eb2ecf29e8eece5a0a4ec69549fec5b4d96ec44ce26ec3fc727
  | 7, 31 => 0xffff2930ffe3db69ffd5cb2cffc52258ff772842ff2a727cfe8ca639fe4335b8fe24b074fda3859cfd8c2e70fd7427a1fd5882e2fd530c65fd3b259dfd3aa633fbdbe9e5fb51d8e2fb238443fb03d5c8fa76edd7fa32c31bf9def08cf9609dd6f916f814f9034649f8cf7ad4f8c09ca0f8afc49af8947d51f8496e23f83ebdf0f82388fef80b1937f7f76408
  | 8, 0 => 0xb1be5f90b172fa80afc23a40af0fb1a0ad60ace0a6ce5cb0a64cf170a643ae40a427b460a08a04309fa9e2a09ebdb2b09b2d4370978f919092fa0fc09200b3008f86c7308f7354708b60375089539ba0872c606083e2abb0836a7ac0793278c076a49b506d4a1070686559d066a8eaf0644431b0617e63905e9753405bdf1830577d0a305495f9e053e39f6050a336704fe9eb404cbdecd049d6dc80454a6310414db550413f7c603d23f180343aaee02f66af402e8104d02cb4b35028c0c5702432c680238056b01a337ca010c547601045c7a00de250d00cd92f600b899dd00b084d1008213cc00731478006abfe40046e71f0037ac000018dd2c001054b4
  | 8, 1 => 0x154661ab14f566e314b9c6cf1462bca9145f7d2214556bda145468ef14504219143328651420dcfa141ef2651419cbc613ea649a13b04710138ec9f9137204e1135b70b11350c6a7132c00b9131c22af13104e3e127c0d19125528501211f22111d1d88811d01b4311b5f32611ac073d11a2a764118ff68a11448ad510b499f8104a35c010409b260fee6a6f0fbb5b380f74b3680f3e57700e80bd940e73140f0e6aa2b70e417f3f0e4076d70e3bbc5e0e24d1280e1f197c0db4c1470d77857f0d5cb0470d2ca1b70d2c34290ce3a1940cc041780c5049be0c3e92340bd7b74b0bd00dad0ba1486e0b92c6de0b82eccd0b65a85a0b64fd180b2a6ba20b299385
  | 8, 2 => 0x20e1de6220b115b5209b60c6208ecb162083192e20788fb4203da2e61f8c092d1f4f14e61f46ec6e1f0a87241eeb40381eae64c41e8d7e0b1e35f3271e0782221dfe10121dfa53131d90ce5d1d7eef7d1d7e0a4a1d2354dc1d0dc18d1d068fc41cf87dfd1cd1a3d41c8006ca1c7609331c59441b1bbb5a841b5c3c411b3864871adf64641ac888a61a68275a1a67b98d1a39254319f3583919c6c4dc19678fbd195342a3193d86ec18d5444418c00f9218a750cd1884d9661866b64a17e28e5a17ded4c917d98272179cf8941757bc7217419b0117004fd616e7228116e6f00316a6462f1663104316358f3816091848158359ff158010611567d7e4155f3bce
  | 8, 3 => 0x2f626d3d2f24a9ea2e76dd162e402b722e06a5692d21dd342ca5f3622c7b3ab82c536ffa2c2ea6ad2c2107d92b8df1b82b57d1a32afe8f892af6f96c2aedf6af2a950ad32a7df1cd2a68081829b7434b299086d829860cfb2971b804292a725a290dad4229089d5128aa56f72813a7c127928d5d27738537275e4f8b274ffa9b270e153b266dffa525c20dcf25b927b0252a731224e237322471e88c240bb98023d1d2f623cfd49523c969c6235b4fbf2325e120231d7619230adf9f2307ac9e2300b10122e9eb6b22d0bd6922ae0416226ff6e2225ac53f2239d343222ca4be21e7683221cbe98421c9c50221a6b3d32163d27c2147529c213df3fd211dff0c
  | 8, 4 => 0x3bb6621b3b6c5e193b38d1943af1b8743a8cdfbe3a5fe96c3a5455dd3a4ebc2a3a27b2b73a17dd9039f6b43839e9825539c9d50c399007543976f1273960505639126c7e38e097ae388dcca5387b64483878c85f383f06d137d8cd563797dc02377b9f8e37526d9b372c3fc836eb919535976d0c3549db89352e2a5c34d0a83334ce7dfc34a00cf7347c53183477f59b345f2860341c5afa340a3bd033ff95e233fc92fb33fa85f133e7513633bda9ef335fc523334f475232f9421c32f7e1ba32e1b0b032df3c4332ce0f31322c9c6431e092cf31d5c51331b3a4e731a832a4319a6640316c405d314651d031068c8b30dc582130bbfefc30270e302fe0b9ca
  | 8, 5 => 0x4900857748bed9b248b258ef48b221a548a9effc48938a1b485f14ef4804d5fc47561d34472e7e7747283cfd4726c7da46d85e8846a8a1954690d291465818dd46332378462b12df462486874510a4ff4493f36c4404551e437bd12c435ac19543078f8a42dbd623429b4c39424f224241d2ba7241b954a341934a81411e225141015d3940d1e0f140b0974a408cc3d1406c6b6f406280f64020f0204003b0793ff3b1183f6e3bb83f3bf0d53f1d96c23ef082153ed8eb393ed789053e86fd5f3e7b4a083e3f71853e3944cd3d43d3a53cd7defb3c8c6c9d3c5455663c34df3a3c2676863c184fef3c1289173c0c633c3bfdefc83bfafc1e3bead0b03bdf20f4
  | 8, 6 => 0x55c4acfe55b018645594c6a35555550854fda57154d6727354b93f23549ad25f54868b3e546f16ef546ba13c543b020354314da953fd039a53f6f41853cb4be353bb540453a4418f538572bb5351cf4e533f63ac5328804f52ec2ba852df7c0652cf2707529923c8521d7e825213f0825200b96a51f39fd2519ed554516d1ac9516c8299509dfff5507a085d502359954fc6e7994faa22814f82f0914f66692a4eff9c054ef289aa4ebd91194eac42e24e9b85bb4e87b64d4e476e524da98e344d5761904cd27fc54cbc5d704c58b0ad4bbe377f4b351fe64b185ace4b0b20564af599194aad6eae4a76d9e44a36c10049fa797b49e94c6949555fd0493d5a93
  | 8, 7 => 0x641b04216419f8996410b2bd640412ce638bafba636ca9f06347fd20633a14946332ef6762af83a562a76eed626bced9620e5e056203ae7862024a23617824c86131a82e60f664b360a201046097cf70607c8671602079f2601d7a36601d656c601356f65fd269615fcb1ddb5fb9fdae5fab27c35f7d64a05ee8150d5edbf8195ed172ca5eb2743b5dfabd505dd164a65d918e7d5d88d69c5c547b085c51b5f85bcd77f65ab618ce5ab113415a5e36e45a583a115a11183859ffe03c59c56d2059c099e658c8d45758bb519858b5df2558808de4587d84c258557965580f5fc257edc10f57c7efc4577513cf5757fb865704611556ba446356661e4755fee27c
  | 8, 8 => 0x71925a98718696437179741c714f526b713dd40870f5dbfb70de5ed770d44f527099da546f2fff5a6f1918b96e0c18906dcb0d2d6db28c726d29fdc26cfcf5106cacef1a6c89e82c6c6a5c636c4845716c0f35376bddf6566bd1d05a6baab2a46b98395b6b8e49d56b67fcb86b57cced6b165fc36ae3be766ae257ff6ad983a46ac452016abd067b6ab7d1e46a9e37a76a8dd1136a8d91556a6fc41c6a27a20769edbb7d6998abfb6941c9a768fdbfec68f6bca168eca5f068c0b16068a3ec48688bdf6967c29c5a66e7c14d66a25c4a66a025b865a7f1b465a0d1c36560d87f65266fab652528ee64b99d7b6462b50a645cca886454f08e644bc5616437c939
  | 8, 9 => 0x84ef2ca084a2e5e68497328f844c6c598410cc4583bfafce83a7478f83a0e0fa835cdcbc82913f7982703ded8206b93781f2489081dd16ed819c95a780f3754e80537a458034919580056adc7f2258ab7e2ce4147e2214977e0c73497d51b0c97d27c8ce7d10b4f17cbc0efb7ca5bef37bd2882e7b8a58867b65c4107b493b557ad3bdb17a467e047a3fbfe07a058b74797bf14578cdc72e7859d3ef784884eb77ffe71077ea4f6177cd118577c61958779f56d97796625a7777b77177623a5776c3ecaf75545f4b751961a774ec57d074ea299274985931748ffe80748a949b744c5cc77400d193736897a97363f53473322296721f221d7212fac571c2fa2d
  | 8, 10 => 0x990ccead9908142f98e72545984d4e8398472a3c9822655197aaf5c79793c34c97383e0897188d8f96e546a696a5c51296148076960fd34d95d43339958e8833956aae839525ea32950be9fd94882bcd93c2b9709322a3da92f25b84928bb8239276b2049275bb0c923cdc0f92168f8a92085614912708dd9067db2a9035213a903509b7900396788ed411f98e8c43ab8decd2e58dae9ed48da34f8f8cb65e248c91e9898c1f5b428c02962a8be55dee8ba359878b4562e58b31208a8a34019288e3b4d688c575898873cb31884897f58829c9218810e076877f784a8766989286fb144f86edc978866edea0865afeb9862ad06985b5c98c85af0ce3850c6a9c
  | 8, 11 => 0xa7cfcdd5a78fea8da7412e11a720db70a6efef84a6c1f16da6aacc1fa670b501a63c6279a62f3f7da603838ba5def07ca569f1a2a4a602daa46e416ba4517c53a3c24f95a3a58a7da315ebbba2fe22daa2a63d0ca25e27d1a22a26a8a1f99f92a1b2aec7a0d3306ca0bf54d2a0926301a05d76a8a0108010a002903a9fb5a3069f8186e09f68a8679f2313169eff3b5c9edd81299e73fc739e3bcc189e0f73929d90fc569d73e40d9d5b89a39d40370f9cb190d59c8e39ce9c86e6679c76cc119c2d8d1f9be095859bbee8a09af4f1e39adfc0409abcb7279a8aff7699fc660d99fac0f599f9873899aa046599a79b59998160d8995c7e07994468d6993fb8ef
  | 8, 12 => 0xbc6a7a0dbc00cc2dbb60d124bb354a2ebaabe707b9e80642b9b91e99b942eb94b92736f6b8cff9d9b8472d5db7dee2b4b73595dfb61c1934b6032389b5d464eeb5b1ac12b5579e1cb47f8750b4412539b42017b7b3ce74f9b381a6b7b37fec85b376b375b340995cb3270dbab326933db2d2d6a2b2acadb8b1eed1ecb1da5124b17b00d7b132484ab0f56c2bb0d076d1b06ee884b06ec013b06e6befb0354eefb020f96faf83ab41af347d0eaf2bedffad7f7afbad4d1b5dac3eaf1eac08488caba5264aab9bab8fab66030cab3ba194ab2a3094aa3fce94a9e68176a963e5a7a946866da92eeb01a9015c32a8cb6c2ca88e03e5a856acc2a834aa9da82953fa
  | 8, 13 => 0xd03adc80d004750ecf6427dacf2a7924cf043061cef68fb3ced11fdcce9ded2ece2cc8fdce234b17cd9f8b86cd9e00d8cd775941cd34de20cc9ff8cacc8d94e3cc293c90cbecae11cbda1862cb740e03ca98b171ca40dfcbc9ca4098c9351a77c8e7d80ac80e3117c710b930c7027fbac5415871c4f802ddc4ba2247c4abe8d1c4285bd0c34a362ac31187b3c2c75249c29c82b9c1f11431c149ce2ac13753f0c12647a8c11f8816c0efa638c0a0eae3c089b454c053e708c02b4a30c02a8012c0285a94c01a211ebfe9b94bbfe5cb00bfe0fc02bf670918bed74ce8bec66fd8be55b070be0d633fbdd4b347bd013231bcf0c3dbbcd3fec3bc87d7f0bc873f25
  | 8, 14 => 0xe6a5cd87e65118bbe63c48d1e6378773e599c291e53efb9de4de89a6e4dc7b0ce4d4cd9be439958fe4308936e39b5ac4e37248aae342017ce2ec0fa1e2d24b33e2a2ceeee1adf2dee110da6ae0afc56be0930053e084ee8cde944f64dda5b298dd84ae39dce1acd9dcd90103dc887696dc78aa70dbd8b98fdbaddc7bdbaa70badb617249db163872da6a469cda6730a7d9cab7a8d93e8c61d933cb34d91cca71d90e440bd8929a8bd8327811d63a1f08d61f7effd5efb305d5c621c1d5b97e78d4c45b94d4208965d41d3cbcd275a6bbd2491cbdd24594e7d1c6a5d3d186c1d0d181100dd175a1a3d127b6c5d10c1cedd0c31960d0b224b7d08a5da8d07e75c4
  | 8, 15 => 0xffccff60ff10122afec75f9ffd68515efd5efd7cfcf578c6fc7f63b2fc3801bbfb974956fb7386a3faeb5780fabfe53bfa660d3ff99bd50cf82388fef802b2b3f75eae62f5c1e1c3f57b8747f53d9a00f49da91ff39e85fbf39b6382f398bae2f38e5f5bf32f362cf2e325eaf269c5e7f2373414f1c10ed1f1578a1bf146191bf12580fbf0cfa90ef08585f2ef2b7e2feeb4bfaceeb3483feea9ec6cee4528b4ecdd5995ec5cb156ebc412aeebb2ce38eb2631ebeae0c1d8eac06f9aea2a6018e919e897e8ac9d5be89d74d2e82442ebe7d16286e7cae9a3e77a5f36e6ca4e6c
  | 9, 0 => 0xf5c1e1c3e2f622ede059f63eddcf75e4d5db65ebcf043061c1fff3ebb8bf67a7b81f6c9eaf6b4932a1649e54979e5bba95c6afa98aab6e5f805f7c74672e5f9660f664b360d99f9b4faac72242e3220129120b7428166d1d2675dec51c0587e8154374e006716fb1
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x60151203a02004074040080f2a8690360151207
  | 5, 0 => 0xcaa004014043481b2a869036550d2066218040e0000001c000000380000000a8a1a40d4040080c00a6083801001030000000f9543481b0aa0100d010d206002002060050041f2a801018014c103002002060054441c0064882b20c0207a8a1a40d4040080e9a8690361540202001082099540080000a6081d45012050021a20b4040080ea28690350100207ca988401804348032a8690364548202a021a40d9543080f1aa410164540201a8a1a40d905048032a86903644c02060029820e004344180000001d450d206a021a40c0053041e0280100310c0207a0200407805448129a86903001511030021a20d91520806808690300140103
  | 5, 1 => 0x140103caa1a40c0054440e1a86101e550d206c021a40d9130081a808010380151107
  | 6, 0 => 0xc8988400000000080000000000000020028020c0000001c00a6083800c0100c89804038443481000a408100000004caa184080043041c00000028014c1070028020e00000008006008364540201000000040043441b1086901e35482010019220580434812808010180000005002002060043441800000018010c103c22124020000000800a6880000000010028020c003204032a8010200000002000000040000000f086490080000000c6202404c130080400a6083800000050021a20d8d21080400a4081000c9105801804078d52080b22011018014d106c8a8040400544400000000000000001caa1840000000013286010180000001
  | 6, 1 => 0xd915208071086902635482020000000e0042440800a0083e010d20300000002004344180000003000000040000000d885348000000001b04c02040018020f8830480c00420820000000700000008004344180000000800000060028020d954308000000000304c0203c2a804058d5208040060083e10c9202a02004068120080400a40808010d106c8a804079150080400a008300140107c221a40600300400000000000000007000000098121080400000010015110680a004080000000000a008380000007000000099130080400a008365500200c2212404000000000000001000000000028020d91320808006408380000006
  | 6, 2 => 0xc0000001c00a008180000004000000080043441b0aa010080000005609804020050041800000008010d1060021a20d9543081318809008010d106000000038d21080b22a6101e214d20086a1840600544414006008364484201c6a9040388534810006208380148101c6a804048120080400a6081e10c92010029020b9430080f224210080000004caa0040991300804008488100000004002802050d43080c00a0081000000040000000d4c40080c00000000010d106c22124040000000c00800818014c1070019220b91520804000000000000002c8a804040030041c0000003c350c203000000018043480c0086883500c4203
  | 6, 3 => 0xb8043480c00a0083e24c02020021a20c0000001f22a4101000000020021a20d803248040000003304c0201c88804038d210804000000280000000c89084020000000f226410080000005002a220a0050041b1820900800c8107c6a904020030041800a00830014d105000000019130081800000008010d10680a004074040080e0060101801401030021a20d8443480c0086883634842010029820ec1300800000000280140102c0192403911008072a8010265500200c021a408812008040000003324c8201609804019030480c00000030014c107a61884078043480f22601030010d106c49804054040080f108690000000000
  | 6, 4 => 0x3803248072262100001511060000000ac1300800000000180140106c888040591310800000000300000000000000080053041c0000001645482020000000995430812988010180000002ca1004040030041c000000180000000000000080000001f22a6101e4540203c0908402000000131aa4100c350c2030028020e0040040f2a86100001001030000000b885348000086883000000000018020c0000001322a4101304c0204000000020030041b20a0900600c9202c2a904020000000800000038014d1060000000800000011886010380140107000000020000001708849016550c2040028020c00434418008008000000003
  | 6, 5 => 0x50d43080f0aa0100e44c8201000000080050040c008688364440201c421a40600000014000000080000006c6a80402005004180064083b24c8201002802060050040c000000300140101caa004094040080c0000002000000050028020e0043441b2260103000000040000000c00000003226010080000001c421a4078d2108040000001b10c020780a00400005344169862101e44c8200c429a401514348180000003405002030000000a0043441b1aa4100c350c203c229a401885348021a8610200000007ca880400000000128064101e150020300000000000000029a8690300000003c8a9840600000000000000180140101
  | 6, 6 => 0xc69084039153080c0086883000c41070019020780324804000000000100103c898040c0000000000000038000e10400000002000000000000003000000020021820e0000001000868830014810160980406000000010240101600c920200000000003244040000001800000000021a20c0000001400a6083a04802020019020e000000080000000434c82030029820f8843480000a608380000002c8a80402000000021a86100001511060019220a0000001c00640838010c107c021a408000000118260102000c9105ca99040191300804008688280084104002902020000000c00000028000000500282200000000180086883644c0202
  | 6, 7 => 0xc02a24080032441400a00830000000000190206000000000064882801481050000000c003244140086883001001030000000991500804000000200000000208804020000000000a008380000000000000000000000000000006210d200002802060050041800000018014c107c8a80403853008040086883304c02000000000c0000001c000000162041201000000060053041c00a008380140107000000098043480c0064880b04c020300000008004344140000003801001040000000c0043040c008688300000007c021a401954008032860101801401070021a20c0000001b2a8090000000000000000034040080c000000000140106
  | 6, 8 => 0x8000000121a86101800000070000000a0000001c008688320480201caa184000053041c00a4082800c8107c021a4018843480c000000300000000c8a904058d5008072260103434c9205000000018043480c000000000000007000000020000001000000004350c203c8a804079153080c00a68836454c2030000000d913208040000003434c42030000000400434418000000200000004caa1840000520414000000363548201000000000052041400a0083000000010021a20c004344140000002001401060028020c000000000080083d01002030021a20c005204140000003d30c820300000001954308110a421008014c107
  | 6, 9 => 0x28020d91320808006008380000005000000019150080c000000380000000c429a4098550080800000018010d106000000018043481b22601030010d106000000000032041c0080081e44022030000000b954008000060083800c01070000000c0000000710a690000000006000000080043040c0000000001481050000000c0053041c0000000800000020000000d884348000000002615402010028020e0020041400a60818014c103c421a4080000001c008008180000005000000000000841322a4100801001030028020e0050041c008688363500200a021a40c0050041b22a610180000004000000000053041f2220100800c8103
  | 6, 10 => 0x404414000000000000004000000000000000c0000000000000040000000c0050041800a6083800000040021a20d8043480322a0100e01512000029820e00000010000000280000006000000000050041800a608180148105001802000030441700a890000000004000000000040040e808690365500204002a220a00000000000000200000005000000080000001182601000010c104caa004014040080c00a888300000000c8990402000000000086883644c0206000000099430080c008688350100203c22124040053041c00000000010d1060021a20c0000001c00868830014c1030029a20a0053041d9264100800c9105
  | 6, 11 => 0xd805448100086882e010d2000028020e0000001202801000010d106c021a408004004100000000001481050020220188534810000000053100203c498040200000010000000200000005c888040200000018000000000000004c8908402000000180080083800c010700000008000000100000002801411000021a20b8054481000000000014c1070000000a0000000c00a40810000000086a18400000000180000002000000040029020b9121080400a6083e3548201c8a80407905048000000000000000000019220a000000100000002d01002030028020c005444100086882e5080201002a220800534418000000064548201
  | 6, 12 => 0x4350c203a01904060050041c00800818014c1030000000c000000000000002000c0107c02a24080000001800a608180000003629884020000001400a0081800000000021a20a00404400000000000000005
  | 7, 0 => 0xb8c40480000000016210d2000000000c0053040c000908180000006caa004018d2108080000003800c11020001c2060053441000000028480e200001082060000840000868830014d1000000000c0000001c000000200000004002902058d4008000000001000841050002c2000000001c0000003069512000001c2060000000400050808000000700000008004244080086882800841010000000c00520408000000300000005c6a90404005004040062083800000060000000a00000010000000380148101c0192402000000182405100001401020029020a00500418000000380000001002082000053040c00000016540e200
  | 7, 1 => 0x21220595430800004208200000005c021a400004244080000002e44c4200a61904060043440c0000003611512000000000000000000000308040500200002a2200000000059264101000000060021a20b8c54480000a0083800000070021a20b8442480824011000000000500212204003004000003080800000060000000e0000001c0020080b20c0203c62024000043441800608800000e103c421a4019540480000a6083800841000000000a0000001c000000100000006caa004000050040c00a6083800000070000000e1203880000808810010c103000000070d4008032a86100001481050000000c00000008000000100012103
  | 7, 2 => 0x20000840c00400808014010300100208000584100009080800c41040018020c0053040c002008100140107001002060041440800600834350c2000000000e0000001c0000002800000020000000c0004840c00640838000000500100206004244080000002800801020001c2060003840c0000000800000060028220000000008000000180100100000802020021040000050808014810100000002000000000040880800000000000000600028404000000080000005c898840000028410008688180000000c21924040000001c00a0081000000050019220a0041041322641000014010340900404000000100000003800c0104
  | 7, 3 => 0xb8843480c000000300012100c8880402005004180000001801401060000000c003004000009081000000070000000e0040040c0005081e44022000000000c00500404000000000140107000000001a3008000000003001401020018020e0040040c0000003000000030008020380544800008008200000006000000080001840b220110000000000c49804040030040c000000363548201002802038d40080ea2a0900000801020000000a0030041c0000003001401010000000e0000001708869000014d1000000000a000084000000000001401070000000c0000001000a6882801401066098040000000014000000380000005
  | 7, 4 => 0xc0000000c00a0083000c9102c22a2400002104071086901801481050021a20b805448000064082000000050021a203913008040001081434c8200002802040042041000820806110d2000000000f0d4308000060083000c41030000000a0032040d926410080000002002902020000001c0086883001481050000000d91210801024010080000007001082080053041c0060083c34c82000000000e0000001c008008180000005002002078d40080c008688100140101c429a401954008031aa01008000000600014203803248080000001654802000000000a000284032242100000000050001c2040032440b22a010180000004
  | 7, 5 => 0x4200004344100009080001401010000000000000002a2a6900000c41030029820e000000100000000000c0100000142080032040c00000038014c107c229a400000000100040880e44c82010000000e0000001400a8882000000040000000e0030440b226210000040103869884060004840c000908200000000000000000000001c00000038580a2000029020400000000008088100104103c40804015143480322a41008010d1060000000c0053440000000008010c103002982060032040c000b0806110d2000000000c0010040400000036010d200001802060050040c0064880e550c2000000000c00000008000000300000004
  | 7, 6 => 0xf804348031820100000c81070000000d950388020280100600c92010000000e0050040c00200820000e1030000000a00000018344210065480200609804020001841000808808000e1040d1804018d4008000000000000c91010021a20c000000170086900000000010000000600210410000000280000005002122020000001000000020000000400000005515048002c01100000c11010000000a0000001c3460100000811020000000e000000180000001655002000000000a160388000062082000000010021a2099121080000000000015110000100200005044100000002800841010000000e00000010000000200104103
  | 7, 7 => 0x190207812108010240101001401070000000a0003840800a6081800000050021220200000010000000380000001002a220c0050040710a690000000006000242000031041f10a6900000000050000000c0040040c0001080000000070028020600320400004208200000003002802060031041f1aa010163040200001902001603880000000020000000400280207884348000086880e5480200c8a80402005204080000003058062000029820e0000001c0000002e550c2000000000600520414000b080000000000d1084000020040c000000200000005000042080000000c0000003e10c12030000000e00434414000000280000005
  | 7, 8 => 0x21a2060050041800a6081800841020000000e0000001d0840100000000060000000a0032440800000036454820200080206000000040086882800000000000000c000284020862100635402010001420000000018008088000000005a8a1a4000003841322a4100801401030000000a0050040c00000020000000500014208000000180000002800000050000000b845048000086881800000030021a202000000000000000800c410700000002002004040005080e54c42000000000c000000180064081e350020000014208000000100000003800000000000000c000000180000002800000000000000c0031040c0064081800c8102
  | 7, 9 => 0xf913008080062081e45482010020a2039050480000a6083800000060018020e00000010006208000000007c6a004019540080034601000014c10700014204004244072264101000000070001c2000000001c3420100000c01070000000e0003840000a608180000001000000000000001c000000280148101001882060000000400000028000e104a8a9a400001004000042081800000070029820e0000000c0000002800c41070000000c1a1008000060081800000050008020200000014344210000000002000000020000001400a6083800401040000000d953208000001082000c910200004202000000140000000a0480201
  | 7, 10 => 0xa61884060000000c00a40808014010700210208000000140000000000c41010000000b8440480000000030014c10300000002002104100080881e550c20086a1840000000014008688180040103000000020004841182601000000e101000000040050040c00000000014c103001002020000001400a88826210d2000000000800018404004008080000002000000040050040800000010014d1050002c2000040440800a0081800401020000000f8453480000000026214d200002802040032040c00648828000210200000006003244140084081800061040000000a0000000c00050808014c1030028020200430410000000380000001
  | 7, 11 => 0x29a20c0000001b008690180006104002002060000000800a008105812200002182080040040c00000028014c1030000000395400800000000363500203000242020032041c0086080000c010700290205913008040009080028022000000000e004244040000003000000060000000800200408008088163500200c02a24000000000c0062081800c0101002a220c0000001c000108000000007002822000004841000a60838000e1000029a20a000000130880900000c01070019020600008410000000300000000609804000001840b2a6210000101100000000080000001c0064081801401070028020c00404400000000200140106
  | 7, 12 => 0x40000840000420806454c203000000001a31080000000028010410380a004000032040c0000000310c02000000000a004204100020080000000070000000c000000172a82100000000060000000c0021041000000030000000400080204000000172a8610000000005c429a4000000001c0009082000000020d1884000a0188000000001e44c82010021a20c0e0088000000002b10c0200002002078c40480400000030014c103c421a40784424808000000080109102609804060000001b2a86100000061000000000e0020040400090820008010100000004000000040000003e210d200000000099540080322a610180002102
  | 7, 13 => 0x6005004040000003e54022000000000e000000140000002801401070300440000504400000000380000005c8a80406002004080000000000000070000000c000000030864900e210d2000028020d8432480800000030010d10000000004000284100000002800000050000000e0e0088000001081801011020300440000000018000908080000007001082000000000c1c03100000021000018020e0000001400000030010d1000000000c0040040c0000002e214d20086a184060053040c0000001800000050000000c003044040064882800000000000000c005204040000001000061020028020c00404413008690000151100
  | 7, 14 => 0xcaa004000032040c00a60838014d100000000040000001c00000008014c103001922040053040c0000003801481050020220800000008008008180140102000000038853480000000030014810100200206003044040062082000c01070029020a0000001800a408100000006c221a406000000140007080038062000000000e0032041c006208265484200c02a2400000000140000003000000040000000c0000001c0000003000000050000000c00000018008608200000006000242080000840c000708080000007609804060003841000000038000000586a1840600520408008488080016104002a220ac130080000a6083b04c0200
  | 7, 15 => 0x218206004344180086881000000010000000e8420080000600800000000700000007804348000000000800000000000000400000018000b080000c81070000000400404408000908200000003002002080054440320a0900000c010300280206000000140000003000000050000c2000043040c000000100141100002002060032441700869018000000600000004000000180000003801401060000000e0042040c00000034050020360980402000000180000002800000060000000d953008000000000800c81030000000e0053041c0000003800c8103002822080040041000030818010d103002122020000001c00a608180000003
  | 7, 16 => 0x14202000284030864900800021030000000a0000001400a008180000006000042060a00880000a608380000005c221a4000000001c0084880800000000028020d905048000000002800000050029820600008404000000300000007ca8804000040040000420808010d103002802040053041c00000020480a2000000000e0e02880000000030010d10000000001880488000005081e448420286a184000000001c000000080000003000000018043480d08401006010d2000000000f91520808000000280000006c8a804050140080c1c051000000000000000000000000180000000000000070002420800000011826010000000003
  | 7, 17 => 0x1c00000010014d100c221a401954308031aa41008014c1030028020e0050041800a4082800000040021a2080002841000000032108020000280206000084102401100000c8107001902060002840c00a6882800000040000000e0000001000000036550c200070044000002840c0000003000000040000000a0050041800420824350c2000000000c1200880000a60838000000600000006000000040000003800c41040000000a000000028080101800c51010000000e0000000c00000030480e200000000060040040c0000002e210d20000004202000000040000003800000060001c2060000001b2a8010000002104
  | 7, 18 => 0x1882040021040c000908180000007c021a4000021040e1a86100000841010000000c0010040000000028010010300082203915208080000003654c82000000000e0000000400000000000e104002802060003840c00a60838000e101002022080032040c00a0083800121010000000800000018006008000000005001082020003840c0000000801481010901c40000000000002008200000007000142020032041c00a00818014c1030000c2060000001c0000003048062000000000e0032040c00400818014c1070000000a0000001400a0080800000070000000c0030041c0064881000000070020020600434400006008180140107
  | 7, 19 => 0x1082080000840322a0100800c910200280206000000180007081801401070000000a0000001000620806550d20000014202000000180003080800801040002c200004344180086081800161000000000c0000001700869000014c103c828240000000004000000280000001001922039153080c00000038000000080a00400000584128062101800000040000000c0040040c0062080644c020100280206000000131260101000401000029820e0000000c000b082000000060000000a0050041c00200818010c10000280207913208000000003000401030021a202005444140080082000c01010018820000000018008688300000003
  | 7, 20 => 0xa0050041800000028014810200004200005204080000001800000000000000200420413008690000000001000802000021041000000028000000480a0040000400410000108180002103000000080032440800090820014c1030000000400000014000000100000005000000020000001582601000000000686a18406000000140086882000c51020000000a00000019024010080000005000042080000001000868830001210486a184000000001800000038000000100000008c13008000000001e214d2000000000b893008040086081e35402010021a20c003244140000000801401020001c20800000018000708100148102
  | 7, 21 => 0xb804348000009080000c4100000000000042040c00a008380000006000000000050041e02801000000000200108206002104080000003e31412000001c208160088000009081e210d2000000000e00000019904210000012103000000000000001c0000001800000060000000c000000180042080635002000018820e003204040007080c350c200000000020000001800a88826550c2000018020c0050040c0000003000000060028020c0000000c0000003000000070000000e0050040c00070800000000600000008005004040000002801481010000000e0000001c00000038014c1030028020600500418004208064402203
  | 7, 22 => 0x4200000000180000003800000040000000c0000001b0886900000000070000000c00544410000000080000002000000080000000000a0083801511000000000c00000014000000300000007c221a4060050040c0000002e110d2000000000000100400006088200151104c8108400004344040000002801481020001c2000054441322a0101000000070000000e0030440c00a4082800841000018020c002044040020082000000020000000e00000010000000380000003c8a804020000001800000006010d203000000020030040c000000300140107c421a400000000180000001800c8103001082000043040c0000003000c9105
  | 7, 23 => 0x42000000001800a60818014810500004200c13008000001082000000070001c2000000001b2a8610000000000000042058d21080000000030000e1000000000c000000080000003e4402200c881c4000000000c00000026010d200000000000040040c0000003e440e2000000000c0040040c00a608180000005001082080030040c0009082000c81030010020a0005841000a0882304c02030002420991038803008690000000003002982078d5208040060082000000000000000e000000180000000e4540201000000059153080c0000003001481010028020e004044040000001800000050000000800048410008088180000003
  | 7, 24 => 0xc00038410000000300000005c2192402000000180000000644802000018020e0054441328401010010d101002a220ac1300800008608180000001000242000050041c0000003e31512000000000a0050041f224010000012103c4080400000000180000003641412000000000000000018000000000000006002982060000001800000038000a1000000000e0031040f10a8900001511050029020588100800000000280000005001082080050041c0000003000000060000000c000000040000002800c0107000042000040040c0000003800000030018820600000018000000380000006002a220800434414000108000000007
  | 7, 25 => 0xcaa18400000000180000003635482010b00440000210413188090100002104c019240200300410000108080000005000000080000000f1020100000000070000000c003204080000002800000070b0244010140080c00a0083e35482020000000c0030040c006008300000006002022000030040c006008080000002000000000040040c00a0080800000070b01c400005204040000000800000060029a208002104000060880800000030010820195400800000908000000007c029a400000000180000003001481050001c2019150080c00a00818000000500282200003044000000000000000060029a20c00000010000000300084104
  | 7, 26 => 0xa0043441400000010014c103caa184000054441800a4082800000070001c20800000010000000332084200002802060043441b1842100000000050000000f8c5448000000003000c0104c22124040043440c0000000000c11020000000a0032441400000030014c1030000000a00434418000b0820000000780a004018c210800006488080000005c62024020032040d82601018000000000080202004344159264101000000000000000e00000018000000363548201c8a804078d50080400000030000e1000000000a0000001400868830014d1040000000a0030040c00070820010c103002a220800430410000908263012200
  | 7, 27 => 0x80003841000400808010d1050029020b8c210800006008000000004000042060000001400a6083b04c0202c6a80402000000080080081e44c02000000000e000000180064081800000070000000e0043040000820820000000700024200004344180000003e5402200000802020000001000a6081e214d200c6a004000000000c00860818000000000024208000000140001082000000060000000a0000001c00000038000000300108208000000180009082000000060029020b9050480000000038014d106002802020050040c0000002800000050029820e00324409904210000000004000042080000001d92641008010c103
  | 7, 28 => 0x28020c005044100000002000000010029820600210414000000200101100c2182400005004080086081e3500200002902020000001f22a610180148105c429a4000000001c00000010000000300108202000484000080081e00c9201000042000000001c000000300000005609804020040040c0000003800c11000000000a0000001c000708000002103000000060000001000600830000000786a1840000400400006008000140107641084000054441300649010014d1040000000d913208040000000000121030000000a00000010000000200000004002002060050041800000028010c1030001c2000050040c00a8880644c0200
  | 7, 29 => 0xe0000840c0060082000c41010000000e0043441800420820010d106c429a4000054441800000020001210400080202005204140086882001001030000000400000003008690000000003c89804000021040c0000001c00c020080a00400000384000000002800841010029a20c0000001400000006010d2000000000a000000140000002e54842000000000d9540080000600838280620000000008120088001c011000000e1000018020e000000180064081800000000000000b01400800140310000000007002802020e00880000600818000000700200206000000180086081800000060000000a0000001800a0880610c1200
  | 7, 30 => 0xd9430080c004208180002101001802000000001c000000380000000000000080000000c0080081800851010000000c0050040c00000028010d1060000000a000000132a42100001091010021a20d8442480400a0882000000060000000c0000001800a688000000006000242080000000800868830000e1000000000e0053040c0000003000000050000000600534410008088200000006002022060000001400a008180000007000000060000001800a0081800121000000000e0043441182601000010d1060d2a24000000841000420818000000400024206004344040000001800021030000000a0021040c00000020000e103
  | 7, 31 => 0x1954008032a801000010d1000000000c00544410000b0800014c1070000000b9132080400a8882000000050000000c0000000c000b08200101104c8908400000000180000002800000040000000c0000001400000030000000000000008c1300800000000180084104c8a80407800488000000003800c9105c61084000000001f226010080084103
  | 8, 0 => 0x21a2000003840c0000003800000060000000a0031040c0080080000c4102000000080041040c0000002800000010029a2000000000c00000038014c10300080200000000140000003000c41000000000a00500404000b0800000000200004204000000180000002800000050000000a00420400000000100000002001082000000000800000038000a103000000060004840000000038000000700100202000000140000002801481020000000e0053040c00000030010d100002a22000000000400000038000000400000002000000040000003000000030000c200000184080000003000c0103000000020000001c008008000000007
  | 8, 1 => 0x202200001004040000003800c4103000000060020040c00000018000e101001882000000001c00000010010c103000000060004840c00000018010d1010000000c003044000062080000000020000000800000008004088080000005000142000003840800000038000000600000002000000000000000800c1100000000000041040c000000380000005000000020000000c00000008000000700000008000084040000001800c01000000000a001004000003081000000020000000e00000014000000380000002000242020000001400000028000210000000002002004000064081800401000000000e00000018006408000000005
  | 8, 2 => 0x2000000140009080000000070021a2000000001800000028000e1000000000a00534400000308000000001000000040000001c0040080000000020000000000000018000908000002102000000060000840c0000002800021010000000a000000080003080000c81030000000c0004840c0001080000000050000000a0000001c0000003800841010000000600000008000000180084103000000020000000c0000003800021000001c202004244080000002801011000001c2000000000c00a0880001001030019220200000004000b080000c11010000000e0000001400010800000e1030000000400400400008688000000005
  | 8, 3 => 0x1c2060000001c00a4080800c0100000000060030440c000000100016100000000060000000c00868800000000100000006003204080000002800c41030001c2040000001800a88800014d1000000000e0002840800820800000e1030000000c0000001c0000003800000070000000a000000040000003800000040021020000210400000908000012102001882040000001800000038000000300108200003004000000000800021030000000e0002840c00a0081800000050000c202000000040007080000000020000000c0043440c00620800000000600210200000000080000002800061000008020600210400000000080000005
  | 8, 4 => 0xc0004840c00000008000000600024200000000040007081800000070000000e005444000005080000c1100002182000053040c0000002800121000000000c0000001c0000003800000060000000e00000018008008180000002000000020000001c00000010001610000000002000000140000003800000000000000c0021040800050810000a102000000020003840c000000180000006000042000000001c0000000801041000000000a003204000000002001511000021a204000000180042080000841000000000a003204040000003800000050008020000038404000000280002103001802000000001c000108000080101
  | 8, 5 => 0xa00000014000000300000005000000020003840000a88800008410100280206001004000000002000000060000420000000004000000200000006000000000032040000000018000000500000008000000180064880800000040000000a00000018000000300000004001082040040040000000038014010300280202005044000082081800000070000000a0031040400000018000e1000000000c0000001800000030010d1010021820000410400000108000012100002022000000001c0020080000000030000000a0000840000000038000000600000006000000040040080000000010000000c00000018000908000000002
  | 8, 6 => 0x1882000000000c0060080800000060000000c0020040c00050808010c103000000080000001400010800004010000024206005444000040080000000050021820000000018000708000012100000000020031040000a68800000e1000000000c0000001400000018000000700202202000084000020080000c11030000000e0031040000000018000000600202206003044040000003800021010000000c003004000060081000061010000000a0000000c0000003800000050000000e00028400000000300000002000000000030440c0000003000000040001c2000030040c0082080000000030000000c00000008000000000012100
  | 8, 7 => 0xc00000000000000280000006000142000000000c000000200000005000000080040040000000010010c100001822000000001c000908000002100002082060000000c0000001800c910100004202000584000084080000000020000000e0003840c0000003000000050001420200210400000000080002100000242000000001400070800000e1000000000a004004000000001000000050000000a0001840000a4080800000020000000e0053040c00000008000a1030019220400000000000000100000006000802020000001c00000018000e1020001420000000018006008000000000000242000000001c000000000101103
  | 8, 8 => 0x1420000504400000000100012101001902040052040800000020000e1020000000c0040440000000008004010300000008004344000084080000000000000000a002104000000003000000020000000200048400000000300040101000042000000000400000038010d1010021a2000000001c0007080800000060001c206000000180000001800c11000000000e00000008000000180000003001082000003840000000038000000400282200000384000060081800000060000000c0001840000000020000000500202200000384000000003800000060000c2000000001c0000000800000010000000600000000000000280000003
  | 8, 9 => 0xc00048400008088000040101001902020000001800070808014d1000021a206000384000000003800121000000000c0000001400868810000a1010001c206000000000060880000c8100000042000000001000a8880000000020000000800000014000000380000007000000060000001c000000280002103000802000002840c0000002800000070020220000000018008008180084100002182000000000400a4080801401030001c200000484000000003800000050000000a00000018000000000002101001822000054440000000000000e10000004206000000180000001000000040000000a00000008000000280000004
  | 8, 10 => 0xe0053440000a008080000006002802060000000c000000380000006000142040000001400000018000000700000008000000080000003800000030000000e00000018000000300000007002102000021040000a8880000000050002420000300400000000280000005000042020000001000a888000000005000000060000001c00620800000000600000006000000080000002000000070000000a0010040c00000008000a1010000000a00000018000108100000006000000080000000c00868808000000600180200000084000000002000000070000000e00504400000000280084103002002000000001400000038010c100
  | 8, 11 => 0x1802020030440400200810000000700202206004344000042080000000070002c2000000001c0007080000061030000000400534400004208180000001000242060003840400000028008110100000006000000180005081000000050000000200000004000000280141100000000080000000c0003081000000010000000a0030040c0001080000000050000000e0000001c00000038000a1010018020000000000000000100000003000000080000001c0001080000000050000000a00310400008008000000006000000060000000c0000002800021000000000c00000004006088000000004000000060000840c006208000002101
  | 8, 12 => 0x1c2020042440400000018000000000000000000284000000002800811020000000e0000000c000000380000004001802000003840000a0080800401000018820600000010000000180000006001902060043440000000018000e1000000000c0032040000a08800000000600192202005344000000002800161000000000a0043440000000030010110000000006000000180000001800000060010020400410400000000280140102000042000000001c000000300000001002182000000000c0000002000121000001c2000000000c00808808000000400000006000000140005080801001000001c20000000008000000300000004
  | 8, 13 => 0xc0000840c0080080001011000000000400504400000000280151100000042000021040000000038000000700024200003044000080880000000050000000c0000001400000038000000000182200000000100000003000121010000000c000000180000002801011010000000c000000140000002800c1101002a22000000001c0001080000401030000000e000000080000002800000060000000e0000001c00200800000000500100202000000000080881000000030000000a002044040060081800000070002c2000000001c00000028000000300188204000000040060881000000050021820600000018000000280012103
  | 8, 14 => 0x218200000484040009080000000030018020000008400000000380084100002982060003840000090800014d1000000000c000000180000003800000030000420000000014000000300100103001802020000001c00000020008010100000002000000140000002800000060000000c0000001c0000002800000030000000e0021040c00090818010d1000000000a00210400000000080109101002a2200000484000000002800000070000000e0000000c0000002800000050000000e002104080000001800161000000000e00424408008088000000007002822000000001c0000002800000070000000400000018000000380000005
  | 8, 15 => 0x1802000000840c000000300000003002182000004840000000030000e1000010820600000010000908180000004000042000003840000000038000000000000006000000000000001800000060000000e0000001800010800010c103001802060004840c0042080000000070000000e0043040000090800000e100000042020005840000010818000e1000000000000000014000708000016100000000080000001400000018010d1030000000e0000001000600800000000300000008000000180000003000c01000000420000000014000000300000005
  | 9, 0 => 0x800000020000000000000004000000180000000000000000000000c000000000000000000000000000000c000000180000001000000000000000c0000000000000010000000000000000000000100000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def NN : Nat → Nat
  | 4 => 13
  | 5 => 85
  | 6 => 322
  | 7 => 640
  | 8 => 280
  | 9 => 23
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 5
  | 5 => 73
  | 6 => 789
  | 7 => 2019
  | 8 => 1016
  | 9 => 26
  | _ => 0
def facts : List SliceFact := [(Restriction13.dom, Restriction13.roots, Restriction13.goal, 9), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 8), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 8), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 8), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 8), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 7), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 7), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 7)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 441, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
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
private theorem tagChecked_432 : ∀ i, 432 ≤ i → i < 441 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 432 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 441 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)) (range_split (range_split tagChecked_156 tagChecked_168) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))))) (range_split (range_split (range_split (range_split tagChecked_216 tagChecked_228) (range_split tagChecked_240 tagChecked_252)) (range_split (range_split tagChecked_264 tagChecked_276) (range_split tagChecked_288 (range_split tagChecked_300 tagChecked_312)))) (range_split (range_split (range_split tagChecked_324 tagChecked_336) (range_split tagChecked_348 (range_split tagChecked_360 tagChecked_372))) (range_split (range_split tagChecked_384 tagChecked_396) (range_split tagChecked_408 (range_split tagChecked_420 tagChecked_432))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 13 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 1 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → dat.check 4 i = true := (range_split z4_0 z4_12)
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
private theorem z5_84 : ∀ i, 84 ≤ i → i < 85 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 84 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 85 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 z5_84)))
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
private theorem z6_312 : ∀ i, 312 ≤ i → i < 322 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 10 312 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 322 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)))) (range_split (range_split (range_split z6_156 (range_split z6_168 z6_180)) (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228))) (range_split (range_split z6_240 (range_split z6_252 z6_264)) (range_split (range_split z6_276 z6_288) (range_split z6_300 z6_312)))))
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
private theorem z7_636 : ∀ i, 636 ≤ i → i < 640 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 4 636 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 640 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split z7_36 (range_split z7_48 z7_60))) (range_split (range_split z7_72 (range_split z7_84 z7_96)) (range_split (range_split z7_108 z7_120) (range_split z7_132 z7_144)))) (range_split (range_split (range_split z7_156 (range_split z7_168 z7_180)) (range_split (range_split z7_192 z7_204) (range_split z7_216 z7_228))) (range_split (range_split z7_240 (range_split z7_252 z7_264)) (range_split (range_split z7_276 z7_288) (range_split z7_300 z7_312))))) (range_split (range_split (range_split (range_split z7_324 (range_split z7_336 z7_348)) (range_split z7_360 (range_split z7_372 z7_384))) (range_split (range_split z7_396 (range_split z7_408 z7_420)) (range_split (range_split z7_432 z7_444) (range_split z7_456 z7_468)))) (range_split (range_split (range_split z7_480 (range_split z7_492 z7_504)) (range_split (range_split z7_516 z7_528) (range_split z7_540 z7_552))) (range_split (range_split z7_564 (range_split z7_576 z7_588)) (range_split (range_split z7_600 z7_612) (range_split z7_624 z7_636))))))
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
private theorem z8_276 : ∀ i, 276 ≤ i → i < 280 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 4 276 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 280 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split z8_36 (range_split z8_48 z8_60))) (range_split (range_split z8_72 (range_split z8_84 z8_96)) (range_split z8_108 (range_split z8_120 z8_132)))) (range_split (range_split (range_split z8_144 (range_split z8_156 z8_168)) (range_split z8_180 (range_split z8_192 z8_204))) (range_split (range_split z8_216 (range_split z8_228 z8_240)) (range_split z8_252 (range_split z8_264 z8_276)))))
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
  · intro i hi; change i < 0 at hi; omega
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
def target (x : Fin 7 → Bool) : Bool := (312259094635040823708927050141510844416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [14, 0]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 8]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115028

theorem PEqualNP.Outside.L_meta_115028 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259094635040823708927050141510844416 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259094635040823708927050141510844416 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312259094635040823708927050141510844416 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312259094635040823708927050141510844416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115028.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [14, 0]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 8]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
