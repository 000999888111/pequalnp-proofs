import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115191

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
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xeae0000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (97, 101), (97, 105), (98, 102), (99, 103), (99, 107), (100, 101), (100, 102), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (96, 101), (96, 102), (96, 103), (96, 105), (96, 107), (96, 109), (96, 110), (97, 111), (98, 111), (99, 111), (100, 111), (104, 111),
  (106, 111), (108, 111), (96, 111)]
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
end Restriction0
namespace Restriction1
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeae0000000000000eac000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364192902785269760, 37, 101)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xeae00000eac00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xffff00000000000000000000
def goal : Nat := 0xeae000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeee00000eae000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 90, 122)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeae0eac00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeee0eae0000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeee0eae0eae0eac00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (65, 73), (66, 70), (67, 71), (67, 75), (68, 70), (69, 71), (69, 77), (69, 85), (69, 101), (72, 73), (74, 75), (74, 78),
  (76, 77), (76, 78), (81, 85), (81, 89), (82, 86), (83, 87), (83, 91), (84, 85), (84, 86), (88, 89), (90, 91), (90, 94),
  (90, 122), (92, 93), (92, 94), (97, 101), (97, 105), (98, 102), (99, 103), (99, 107), (100, 101), (100, 102), (104, 105), (106, 107),
  (106, 110), (106, 122), (108, 109), (108, 110), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123), (116, 117), (116, 118),
  (120, 121), (120, 122), (124, 125), (124, 126), (64, 70), (64, 71), (64, 73), (64, 75), (64, 77), (64, 78), (64, 85), (64, 86),
  (64, 87), (64, 89), (64, 91), (64, 93), (64, 94), (64, 101), (64, 102), (64, 103), (64, 105), (64, 107), (64, 109), (64, 110),
  (64, 117), (64, 118), (64, 119), (64, 121), (64, 122), (64, 123), (64, 125), (64, 126), (65, 127), (66, 127), (67, 127), (68, 127),
  (69, 127), (72, 127), (74, 127), (76, 127), (81, 127), (82, 127), (83, 127), (84, 127), (88, 127), (90, 127), (92, 127), (97, 127),
  (98, 127), (99, 127), (100, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (115, 127), (116, 127), (120, 127), (124, 127),
  (64, 127)]
def dictW : Nat → Nat
  | 0 => 0xf000f000f000f0000000000000000000cc00cc00cc00cc000000000000000000aa00aa00aa00aa00000000000000000055005500550055000000000000000000330033003300330000000000000000000f000f000f000f00000000000000000000ffff0000ffff000000000000000000000000ffffffff0000000000000000
  | 1 => 0xfff0fff0fff0fff00000000000000000f0f0f0f0f0f0f0f00000000000000000f000f000f000f0000000000000000000c0c0c0c0c0c0c0c00000000000000000a0a0a0a0a0a0a0a0000000000000000050505050505050500000000000000000303030303030303000000000000000000ff00ff00ff00ff0000000000000000
  | 2 => 0x3f003f003f003f00000000000000000033ff33ff33ff33ff00000000000000003333333333333333000000000000000033003300330033000000000000000000303030303030303000000000000000002a2a2a2a2a2a2a2a00000000000000002222222222222222000000000000000011111111111111110000000000000000
  | 3 => 0x55ff55ff55ff55ff0000000000000000555555555555555500000000000000005500550055005500000000000000000050f050f050f050f000000000000000005050505050505050000000000000000044cc44cc44cc44cc0000000000000000444444444444444400000000000000003f3f3f3f3f3f3f3f0000000000000000
  | 4 => 0xa8a8a8a8a8a8a8a80000000000000000a0a0a0a0a0a0a0a00000000000000000a000a000a000a0000000000000000000888888888888888800000000000000008800880088008800000000000000000080808080808080800000000000000000777777777777777700000000000000005f5f5f5f5f5f5f5f0000000000000000
  | 5 => 0xaaaaaa00aaaaaa000000000000000000aaaa8888aaaa88880000000000000000aaaa0000aaaa00000000000000000000aaa8aaa8aaa8aaa80000000000000000aaa0aaa0aaa0aaa00000000000000000aa88aa88aa88aa880000000000000000aa22aa22aa22aa220000000000000000aa00aa00aa00aa000000000000000000
  | 6 => 0xaaeeaaeeaaeeaaee0000000000000000aaafaaafaaafaaaf0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa00000000000000000000aaaaaaaaaa00aa000000000000000000aaaaaaaaa0a0a0a00000000000000000aaaaaaaa888888880000000000000000aaaaaaaa000000000000000000000000
  | 7 => 0xc4c4c4c4c4c4c4c40000000000000000c0f0c0f0c0f0c0f00000000000000000c0c0c0c0c0c0c0c00000000000000000c000c000c000c0000000000000000000bbbbbbbbbbbbbbbb0000000000000000afafafafafafafaf0000000000000000af00af00af00af000000000000000000aaffaaffaaffaaff0000000000000000
  | 8 => 0xccccc0c0c0c0c0c00000000000000000cccc0000cccc00000000000000000000ccc8ccc8ccc8ccc80000000000000000ccc0ccc0ccc0ccc00000000000000000ccc0ccc0c0c0c0c00000000000000000cc88cc88cc88cc880000000000000000cc00cc00cc00cc000000000000000000c8c8c8c8c8c8c8c80000000000000000
  | 9 => 0xcccfcccfcccfcccf0000000000000000cccccccccccccccc0000000000000000cccccccccccc00000000000000000000ccccccccc0c0c0c00000000000000000cccccccc888888880000000000000000cccccccc000000000000000000000000cccccc00cccccc000000000000000000ccccc0c0ccccc0c00000000000000000
  | 10 => 0xeaeaeaeaeaeaeaea0000000000000000eae0eae0eae0eae00000000000000000eaaaeaaaeaaaeaaa0000000000000000e0e0e0e0e0e0e0e00000000000000000dddddddddddddddd0000000000000000cfcfcfcfcfcfcfcf0000000000000000cececececececece0000000000000000ccffccffccffccff0000000000000000
  | 11 => 0xeeee0000eeee00000000000000000000eecceecceecceecc0000000000000000eec0eec0eec0eec00000000000000000eeaaeeaaeeaaeeaa0000000000000000ee00ee00ee00ee000000000000000000ee00ee00aa00aa000000000000000000ecececececececec0000000000000000eccceccceccceccc0000000000000000
  | 12 => 0xeeeeeeeeeeeeeeee0000000000000000eeeeeeeeeeeecccc0000000000000000eeeeeeeecccccccc0000000000000000eeeeeeeec0c0c0c00000000000000000eeeeeeee000000000000000000000000eeeeeecceeeeeecc0000000000000000eeeecccceeeecccc0000000000000000eeeeaaaaeeeeaaaa0000000000000000
  | 13 => 0xf0f0f000f0f0f0000000000000000000f0f0c0c0f0f0c0c00000000000000000f0f0a0a0f0f0a0a00000000000000000f0f00000f0f000000000000000000000f0e0f0e0f0e0f0e00000000000000000f0c0f0c0f0c0f0c00000000000000000f0a0f0a0f0a0f0a00000000000000000f000f000f000f0000000000000000000
  | 14 => 0xf5f5f5f5f5f5f5f50000000000000000f3f3f3f3f3f3f3f30000000000000000f3f0f3f0f3f0f3f00000000000000000f1f1f1f1f1f1f1f10000000000000000f0fff0fff0fff0ff0000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f000000000000000000000f0f0f0f0000000000000000000000000
  | 15 => 0xfafafafafafafafa0000000000000000fafafafaf0f0f0f00000000000000000fafaaaaafafaaaaa0000000000000000faf0faf0faf0faf00000000000000000faaafaaafaaafaaa0000000000000000fa00fa00fa00fa000000000000000000f8f8f8f8f8f8f8f80000000000000000f8f0f8f0f8f0f8f00000000000000000
  | 16 => 0xfcfcfcfcf0f0f0f00000000000000000fcfcfcfccccccccc0000000000000000fcfcfcfc000000000000000000000000fcfcf0f0fcfcf0f00000000000000000fcfc0000fcfc00000000000000000000fcf0fcf0fcf0fcf00000000000000000fcccfcccfcccfccc0000000000000000fc00fc00fc00fc000000000000000000
  | 17 => 0xff00ff00000000000000000000000000ff00f000ff00f0000000000000000000ff00aa00ff00aa000000000000000000ff00aa00aa00aa000000000000000000ff000000ff0000000000000000000000fefefefefefefefe0000000000000000fe00fe00fe00fe000000000000000000fcfcfcfcfcfcfcfc0000000000000000
  | 18 => 0xff50ff50ff50ff500000000000000000ff33ff33ff33ff330000000000000000ff11ff11ff11ff110000000000000000ff0fff0fff0fff0f0000000000000000ff00ff00ff00ff000000000000000000ff00ff00ff0000000000000000000000ff00ff00cc00cc000000000000000000ff00ff00aa00aa000000000000000000
  | 19 => 0xffaaffaa000000000000000000000000ffaaff00ffaaff000000000000000000ffaaaaaaffaaaaaa0000000000000000ffaa0000ffaa00000000000000000000ffa0ffa0ffa0ffa00000000000000000ff88ff88ff88ff880000000000000000ff80ff80ff80ff800000000000000000ff55ff55ff55ff550000000000000000
  | 20 => 0xfff0aa00fff0aa000000000000000000fff00000fff000000000000000000000ffeeffeeffeeffee0000000000000000ffccffccffccffcc0000000000000000ffccffccff00ff000000000000000000ffccffcccccccccc0000000000000000ffc0ffc0ffc0ffc00000000000000000ffaaffaaffaaffaa0000000000000000
  | 21 => 0xfffafffafffafffa0000000000000000fff0fff0fff0fff00000000000000000fff0fff0fff0ff000000000000000000fff0fff0ff00ff000000000000000000fff0fff0f0f0f0f00000000000000000fff0fff0000000000000000000000000fff0ffc0fff0ffc00000000000000000fff0ff00fff0ff000000000000000000
  | 22 => 0xffffaaaa000000000000000000000000ffffaa00ffffaa000000000000000000ffff8888ffff88880000000000000000ffff0000ffff00000000000000000000ffff0000f0f000000000000000000000ffff0000aaaa00000000000000000000ffff0000000000000000000000000000fffcfffcfffcfffc0000000000000000
  | 23 => 0xffffccccffffcccc0000000000000000ffffcccccccccccc0000000000000000ffffc0c0ffffc0c00000000000000000ffffaaaaffffaaaa0000000000000000ffffaaaaffff00000000000000000000ffffaaaaf0f000000000000000000000ffffaaaaaaaaaaaa0000000000000000ffffaaaaaaaa00000000000000000000
  | 24 => 0xffffff00ffffff000000000000000000ffffff00ff00ff000000000000000000fffff0f0fffff0f00000000000000000fffff0f0ffff00000000000000000000fffff0f0f0f0f0f00000000000000000fffff0f0f0f000000000000000000000fffff0f0000000000000000000000000fffff000fffff0000000000000000000
  | 25 => 0xfffffffff000f0000000000000000000ffffffffcccccccc0000000000000000ffffffffc0c0c0c00000000000000000ffffffffaaaaaaaa0000000000000000ffffffffaaaa00000000000000000000ffffffffaa00aa000000000000000000ffffffff888888880000000000000000ffffffff000000000000000000000000
  | 26 => 0xffffffffffff00000000000000000000ffffffffff00ff000000000000000000fffffffff0f0f0f00000000000000000fffffffff0f000000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x922448cfffffff861818c0c60f8c70e1c1fffffffc0fc03e01f003e07f01ffffffffe001fff0007fff0007ffffffffff0000007ffffff
  | 1 => 0x102040c000000006001800c00f8060c181800000000f003801c00382850a2a000000006601b00d83db2850a0afffffff0cc0320190012
  | 2 => 0xa142828000000019806c036006d264c98bffffffcc30f08784380a8912243ffffffe60608304184033c78f1ffffffff0ff03f81fc1ff
  | 3 => 0xbefdfbffffffff9ff9ffcffe7ffd76edd9fffffffccfcf3e79f383c83060c000000006007803c01c001932646000000003c38e1c70c0e
  | 4 => 0x512244c000000066061830c18f8050a145400000000cc03601b07b40810222000000000600300183c3e2c58a8ffffffffc0c706383210
  | 5 => 0x61c387000000007807e03f01f007fbf7effffffffffff1ff8ffcfffcd9b373ffffffff878e3c71e7e2c2850a00000000f00c406203200
  | 6 => 0x5122444000000066061830c1808064c991800000000f0e3871c3038122448400000000187043821805fffffffffffffffffffffffffff
  | 7 => 0xffffffffffffffffffffffffffffaf5ebabffffffff33fc9fe4f849870e1c00000001e01f80fc07c00a2448980000000cc0c3061831f0
  | 8 => 0x3dfbf7f7ffffffff9ffe7ff3ffe7fffffeffffffffffffffffffe1f
  | 9 => 0x81020a000000001800600300f600000040000000000000000007800000000000000000000000000001020404000000003000c006000c
  | 10 => 0x8000000000000000000f00408101000000000c003001800300810222000000000600300183c2000000000000000000000000000
  | 11 => 0xa00280000000001980000360000508141000000000cc03001b00302800a00000000006600000d80001020414000000003000c00601ec
  | 12 => 0xa140000000000019806c000000050a004000000000cc03600007802850808000000006601b00c00181428000000000003300d8000000
  | 13 => 0xe1c38b800000001f807c03e0f7c70e1c5fffffffc0fc03e01f07bc2850a2a000000006601b00d83da1428500000000003300d806c000
  | 14 => 0xfb76edefffffffff9e3ef1f79fed76edddfffffffccfcf3e79f3fbc83060c000000006007803c01c013c78f1ffffffff0ff03f81fc1ff
  | 15 => 0x48912100000000061c10e086010810206000000003000c006007c0000000000000000000000000000000000000000000000000000000
  | 16 => 0x8000000000000001c000000000448911000000000c0e3071830300204080000000000070038018001020404000000003000c006000c
  | 17 => 0xc00000000000001e00000000000600980000000000f000071c00002244888000000006071838c1818010204000000000003801c00c00
  | 18 => 0xc98202000000001e1c70030006064c000000000000f0e3800000003204c80000000007870038e18001802600000000003c0001c70000
  | 19 => 0x8e9d3a3fffffff81f9c7ce3e607864c991800000000f0e3871c30383264c00000000007871c38e00001930000000000003c38e0000000
  | 20 => 0xfdfbf777ffffffffe7ff3ff9f0f576edd9fffffffccfcf3e79f383c3a74e8e000000007e71f38f981f3d7af5ffffffff0ff3bf9dfcdff
  | 21 => 0xa1428a8000000019806c0360f680000040000000000000000007802850a2a000000006601b00d83da0000010000000000000000001e0
  | 22 => 0x8102000000000001c00e00600004000000000000000e0000000003264cac000000007871c38e1bdc1932646000000003c38e1c70c0e
  | 23 => 0xe01380000000001f8000e3e000064c991800000000f0e3871c3038020408000000000007003801800152a555000000003338d9c6cded
  | 24 => 0xe9c000000000001f9c7c000000074c9d1800000000fce3871f30383a64e8c000000007e71c38f981c1c2a715000000003f00d9c7c1ed
  | 25 => 0xe9d3ab800000001f9c7ce3e6f7874e9d1800000000fce3e71f30383a74c8c000000007e71f38e181c1d38000000000003f38f8000000
  | 26 => 0x4102048000000060060030018f0208102000000003003001800c00104081200000001801800c0063c082040800000000c00c006003000
  | 27 => 0x5102440000000066060030c1800280120000000003300001860000140090200000001980000c3003c0a0048000000000cc00006180000
  | 28 => 0xdf3e7cffffffffe7fe1ff0ff8ffa891226000000033030c1860c7c144890000000001981860c300000a2400000000000cc0c300000000
  | 29 => 0xf5ebd7d7fffffffe67f93fc9ff979b366e7ffffffff0f1c78e3cfc5c58b1700000001f818e0c7067e1e2c58b8ffffffffc0c7063833f0
  | 30 => 0x4b162ca8000000619e06f0378f6a08102000000003003001800c00164c993800000019e1878c3c63f8a2448980000000cc0c3061831f0
  | 31 => 0x5b366ce8000000679e1ef0f78fead9b226000000033cf0f7860c7c16859a2a00000019e601bc3d83daa2448980000000cc0c3061831f0
  | 32 => 0x5c03700000000067e0003ef800028d1a3600000003303ec1f60f7c1366cd8c0000001879f1cf8e781c83060c00000000c00f807c03c00
  | 33 => 0x5dba44c000000067e7df30c18f82edc991800000033f3ef871c303976e000000000019f9f7c0000000ba46e980000000cfcc307df31f0
  | 34 => 0x600380000000007800003f000002fdfbf7c00000033ffefff7ff7fd060c1800000001801f00f807800bb76ede0000000cfcfbe7df3dfe
  | 35 => 0x61c000000000007807e000000003081c2000000003c03001f80c001800e0000000001e00000fc00000c0000000000000f000000000000
  | 36 => 0x61c387000000007807e03f01f0030e1c0000000003c03f01f80000187040800000001e01f803801800c3800000000000f00fc00000000
  | 37 => 0x71e3c7400000007e07f83fc1f0879f3e7e7ffffffff0ffc7fe3ffc7c78f1d1ffffffff81fe0ff07c21dfbf7e7ffffffff3ffcffe7fe0f
  | 38 => 0x61c387800000007807e03f01ff034e9d3900000003cc3f31f98f831870e1c00000001e01f80fc07c01ebd7aeaffffffffccff27f93e12
  | 39 => 0x6bd40000000000799fe6c00000035e1d7800000003ccff01f9bf801a85ea2a0000001e6601bfcd83dad4075000000000f330007e6c000
  | 40 => 0x6ddb870000000079e7e73f01f0036ec99180000003cf3f3871c3039870e1c00000001e01f80fc07c00d7af5f50000000f33fcdfe6ffed
  | 41 => 0x7003c0000000007e00003fc00003801e0000000003f00001fe00001bf7efee0000001e7ff9ffcfffdedbb76e60000000f3cfce7e73e0e
  | 42 => 0x71e244c00000007e07f830c18f838f000000000003f03fc00000001c70f1c00000001f81f80ff07c00e3878e00000000fc0fc07f83e00
  | 43 => 0x7bf7efe80000007f9ffefff7ffeb8f1e3e00000003f03fc1fe0ffc1c78f1c00000001f81fe0ff07c00e3c70e00000000fc0ff07e03e00
  | 44 => 0x7e0240000000007ff80030c00003f0014000000003ffc00001b0001f8000000000001ffe0000000000fbf7efe0000000ffcffe7ff3ffe
  | 45 => 0x7e1400000000007ff806c0000003f01fc000000003ffc001fff0001f84fe080000001ffe018fff8018fc07f000000000fff0007ffc000
  | 46 => 0x7e17f8000000007ff806fffe0003f0b20000000003ffc0378600001f850a2a0000001ffe01b00d83dafc285000000000fff00d806c000
  | 47 => 0x7e9bfa300000007ff9c73ffe6073f4c99180000003ffce3871c3039f80fe000000001ffe000fff8000fc2ff150000000fff00dfffc1ed
  | 48 => 0x7f2244c00000007ffe1830c18f83f9120000000003fff0c18600001fc800000000001fff8600000000fe07f800000000fffc007fff000
  | 49 => 0x7fc3ff000000007fffe03ffff003fe1c3800000003ffff01f80f801fc8ff300000001fff860fffe3e0fe47f000000000fffc307ffc000
  | 50 => 0x7ffc28000000007fffffc0360003ffe00000000003fffffe0000001fff08080000001ffffff00c0018fff80000000000ffffff8000000
  | 51 => 0x7ffe04000000007ffffff0018003ffe99180000003fffffe71c3039fff00000000001ffffff0000000fff85150000000ffffff806c1ed
  | 52 => 0x7ffff8000000007ffffffffe0003fffc3800000003fffffff80f801fff91300000001ffffffc3063e0fffc8000000000ffffffe180000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x8102002080840420c00000000000000000000000000000000000001fc07e001bff0007efe00000000001fff0000006fffeff
  | 1 => 0x3870e186a81b40da0db00000000183060c25009804c00d800000000a142840a20290148348000000002040810840220110012
  | 2 => 0x1418306091064832430480000000400000082080040000000000000102040820408204104020000000070e1c30d503681b41b6
  | 3 => 0x1f9f3e79ff97fcbfe3df80000000e0c1830ca8b24592182400000007060c186545922c90c12000000030204082282881440408
  | 4 => 0x20a1428220a0850428e000000001a5cb97158d3669b35f24000000092a54a8a868a3451a782000000000000000000000000000
  | 5 => 0x3c3870e3953649b24b24800000013d7af5d75d1de8ef4fdc000000092a54a8a868a3451a78200000004850a145024412209241
  | 6 => 0x4142850c424912489409000000025a3468ea72c9964ca0d80000001250a143519644b22502400000007972e5c76b6d9b6cd7c9
  | 7 => 0x4bc78f1d6ed9b6cdb4db000000024a14286a32c89644a04800000012102041411600b0050000000000878f1e38d5936c9b69b6
  | 8 => 0xfffffff901020401004402202047ffffffc102040804001000800900000001b7af5ebf9fee7f73f7a60000000bab56adbaebeb5f5ae1b
  | 9 => 0xfffffffb2b56ad238a4e5272af67ffffffd152a5491450528294793ffffffe80810208008004002081fffffff242850a03008c046042c
  | 10 => 0xfffffffb6bd7af2b9a6ed376bf6fffffffdb1e3c794c933499a59b7ffffffed2e5cb8ac69b34d9af93fffffff6870e1c5224c92649649
  | 11 => 0xfffffffb6b87ae2b9a649376b64fffffffdb4a3d295cc2309bb12b3ffffffeda01e80ae60004dd8101fffffff6d7af5e5734dda6ed7ed
  | 12 => 0xfffffffb6bd70e2b9a6ed324ba4fffffffdb5ea5495cd3768294793ffffffedaf4a14ae69bb08c0a59fffffff6d7a0005734dd8000100
  | 13 => 0xfffffffb7bf7efafba7fd3febfffffffffdb5ebd795cd3769bb5fb7ffffffedaf5ebcae69bb4ddafdbfffffff6d7af405734dda6ec180
  | 14 => 0xfffffffb6bd7af2b9a6ed376bf6fffffffdf5ebd79dedb76dbb5fb7ffffffef0e1c38e54d926c92c93fffffff6f7efdf5f74ffa7fd7ff
  | 15 => 0xfffffffcb468d1d4e5932c9941b7ffffffe1e3c78e3564db26da6dbfffffff0d1a34712924c926506dfffffff80810208009004802800
  | 16 => 0xfffffffdb568d1d5e5d72c9941b7ffffffed2a54aa8e2e31718b0b3fffffff6142851451710b885811fffffffa6ad5ab8b49ae4d72c3e
  | 17 => 0xfffffffdb468d1d5e5932c9941b7ffffffed805602af080175c0003fffffff6d5ab5757975cbae587dfffffffb6ad5ababcbae5d72c3e
  | 18 => 0xfffffffdb5628555e5d70a302167ffffffedab0002af2eb84000003fffffff6d42b51579710bae5811fffffffb68d5a3abcb265d72836
  | 19 => 0xfffffffdb56ad5d5e5d72eb961f7ffffffedab56aeaf2eb975cb0fbfffffff6d5ab0157975cbae0001fffffffb6ad1a3abcbae5932836
  | 20 => 0xfffffffdb56ad5d5e5d72eb961f7ffffffefaf5ebeefafbd7deb8fffffffff7d7af5f77d7debef5c7ffffffffb7af5ebafdbbeddf6dbe
  | 21 => 0xffffffff7fffffefbefff7fffffffffffffbffffff7df7ffbfffffffffffffdbf7efdae7bbbdddffdbfffffffc7cf9f3cd5d36e9b79f6
  | 22 => 0xffffffffc78f1e7957e4bf25f24ffffffffe3c3873cabf24d925927fffffffefdfbf7dfbf7dfbefbfdffffffff6eddbbebcfae7d73c7e
  | 23 => 0xfffffffff80fe07ff9003ffe0407ffffffffbf7effefbfbdfdef9ffffffffffdfbf7ff7dfdefef7cffffffffffdfbf7ef7bfddfeeffed
  | 24 => 0xfffffffffff0007fffffc8000807ffffffffff7fffffffbdffffbfffffffffff5bfd7fff75cfffd97dfffffffff7bfdefff6ddfffd7ed
  | 25 => 0xffffffffffffffffffffffffffffffffffffffffaffffffffffb6fbffffffffffeb57ffffffbae5a7dfffffffffff1a3ffffffd932936
  | 26 => 0xfffffffe3e7cf9e6ae9b74dbcfb7fffffff1b366cf253499a4ce1dbfffffff8b972e58a3a29d14f3c9fffffffc0c1830c00d006803840
  | 27 => 0xfffffffe3e0cf866ae8034dbc607fffffff1e3678f356499a6da2dbfffffff8e973a59aa829d36a3c9fffffffc7019c0cd500069b4080
  | 28 => 0xfffffffe3e7cf9e6ae9b74dbcfb7fffffff1f3e7cf3574dba6de7dbfffffff8f9f3819aba6dd368301fffffffc7ce000cd5d368000100
  | 29 => 0xfffffffebe7cf9f6ef9b7cdbcfb7fffffff3f7efdf75f5dfaefefdffffffff9fbf7efbafaefd77f7effffffffc7cf9f3cd5d36e9b79f6
  | 30 => 0xffffffff6fdfbf6b9eeef777ff6ffffffffa3c78f348b725b92f927fffffffcfdfbf79ebb7ddbefbfdfffffffe7efdfbcf5dbeedf7dfe
  | 31 => 0xffffffff7fffffefbefff7fffffffffffffbffe7cf7df7ffa6de7dbfffffffdef7fbdbee9bbdffafdbfffffffeffffffdf7dffeffffff
  | 32 => 0xffffffffb80ee077e9003efa0407fffffffdfbf7efbf7efbf7df7fbfffffffeddbb77d79f5cfae78fdffffffff0e1c38e28f887c43c48
  | 33 => 0xffffffffbf7cf9f7efdf7cdbcfb7fffffffdfbd6afbf7efb75cb4fbfffffffefdc001dfbf7d2000201ffffffff7cfdf3efdf36fdf79f6
  | 34 => 0xffffffffc00f007951003f240007fffffffffffffffffffffffffffffffffff1e3c79e55f92fc97c93ffffffff7efdfbefdfbefdf7dfe
  | 35 => 0xffffffffc780007957e488000007fffffffe3078c3cabc01f92e103ffffffff0e3c39e54d92fc92c93ffffffff870e1cf2a6c93649649
  | 36 => 0xffffffffc78f1e7957e4bf25f24ffffffffe3c7803cabf25f920003ffffffff1e2851e55f92b885811ffffffff8f0e1cf2afc93649649
  | 37 => 0xffffffffd7af5efd77f5bfadf2dffffffffe7cf9f3daff67fb3ff27ffffffff1e3c79e55f92fc97c93ffffffff8f1e3cf2afc97e4be49
  | 38 => 0xffffffffefdfbf7bdfeeff77ff6fffffffff3e7cfbcebf35f9af9b7ffffffff9f3e7de75f9afcd7cdbffffffffaf5ebdfaefeb7f5be5b
  | 39 => 0xffffffffefd0007bdfeec8000807ffffffff7c7df3deff25fbbfb27ffffffffaf7ebdef6dbbfddafdbffffffffd01f40f7b2007eec080
  | 40 => 0xfffffffff7ef1e7df7f7bf25f24fffffffffbf56afefbfbd75cb0fbffffffffdfbf7ff7dfdefef7cffffffffffdfbf7ef7bfddfeeffed
  | 41 => 0xfffffffffb8fee7ffb64bffeb64fffffffffc07f03ffc801fff0203fffffffffffffffffffffffffffffffffffefdfbffbefef7f7be7f
  | 42 => 0xfffffffffffcf9fffffffcdbcfb7ffffffffff8003fffffe4000403ffffffffffbfffffffdeffffdffffffffffff1ffcffffc97fffec9
  | 43 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9fffffffffff93fffffffffffe3cfffffffe4bf49
  | 44 => 0xfffffffff80ce07ff9003cda0407ffffffffc03d03ffc800dbb0203ffffffffe00001ffe4002000001fffffffffffffffffffffffffff
  | 45 => 0xfffffffffbd0007ffb6ec8000807ffffffffdc7f73ffdb25fff5b27ffffffffe53f95ffe518fff8959fffffffff01fc0fff2007ffc080
  | 46 => 0xfffffffffbdfe07ffb6efffe0c07ffffffffdee703ffdb77e6d0603ffffffffef5ebdffedbb6ddafdbfffffffff7af40fff6ddb6ec180
  | 47 => 0xfffffffffd6ff5fffdd73fff65f7ffffffffeb56afffeeb975cb0fbfffffffff1bfc7fff64cfffd16dfffffffff7bfdefff6ddfffd7ed
  | 48 => 0xfffffffffe7cf9ffff9b7cdbcfb7fffffffff3e703fffcdbe6d0603fffffffff9c001fffe6d2000201fffffffffc1ff0ffff007fff8c0
  | 49 => 0xffffffffff8ffe7fffe4bffff64ffffffffffc78f3ffff25f92f927fffffffff9ffe7fffe6dffff3edfffffffffcffc0ffff36fffc180
  | 50 => 0xfffffffffff7a07fffffdb760c07ffffffffffb873fffffed925d27ffffffffffca15ffffff28c0a59ffffffffffe000ffffff9000100
  | 51 => 0xfffffffffffc187ffffffc01ca07ffffffffffd6afffffff75cb4fbffffffffffe347ffffffb26526dffffffffffef5effffffb6ed7ed
  | 52 => 0xffffffffffffe07ffffffffe0c07fffffffffff8f3fffffff92fd27fffffffffff3e7fffffff36f3edfffffffffff9c0fffffff9b4180
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x8c72663ad47353
  | 3, 0 => 0x8c724e344b99372664c3ad4e354937147354
  | 4, 0 => 0xc8b493564e5d3937247355c393714e355c8b4a188575c8a7724e3559f9c724e285c8b4725d355b7937261355c9b59372675cfc0ae4e355c293724e355b993724e345b3937265355d38c724e355cb8d724e355b893724e355b2ac724e3559385833d355b1ad724e355d0937248355b4907265355b3ac724e355b4937264355c8b4a07c5e5ba93724e355c8b468442b5c8a87248355b1937266355c8b45b54245c490724e355bb93724c355
  | 5, 0 => 0xb49072704e356cab693724e356ccbb93724e356c8b4725e5b356c8b4937267406c8b499724e356d1b4ac724e356c8bd93883d356c8b4725c4e286c8b4936b4e356c8b493593d356c8b4a172574e6c8bf937260356c8b4937267316b293724e35306c8b4a9724e356c8b4ae6f4e356c8b49372442b6c193726c4e356c8b4a47244356c8b4937266356c89383723d356c8b493754e356cdb4937267356d2b4ab724e356c8935f544e356b4a09f724e286d1bb93724e356c8aea6684e356c8b4a17244356c8b493843d356c88b724e352f6
  | 5, 1 => 0xc8b6ae724e356c8b4937244356c8b4a4725b356c8b6a0724e286c9b4937267356c89388833d356ccc493724e356c8b497724e356c9b4937267246c193724e352d6c893726c48356c8b472675b246c8b4725b4e356c8b493544e286c8b693725e356c893726e46356c8b493784e356c8b4934e3e356c8b4ad724e356c8b4725b3d356c8b4ae6844356ccb4ac724e356d3b993724e356d1c493724e356c8b48c724e356c8b4ae93574e6c8b4937c674e6c8b4ae6a4e356c8725f5b4e356c8b493883d356c8b4936754246c8b493544e356
  | 5, 2 => 0xd3c393724e356c8b493724e2b6c8b4ae725e356c8b4937243356ccb4937265356c8b4a0725e286c8b4724e39356c8b45b544e356938583724e356c8b49372554e6c8b4725a4e356c8a6724e35286c8b4a172673569f9c93724e356b49f724e35286c8b4937245356c8b493724e296c8b4a1724e356c8b4934e351c6b490724e35306c8b4937c4e2b6c8b49372574e6c8b4725e41356c8bda1724e356c8b493574e266c8b49372351a6aaa693724e356c8b4ae684e2b6d1b4937265356c8b4937f4e2b6c8bd9372574e6c8b6937c4e356
  | 5, 3 => 0xc8b4937262356c8b493823d356c8b4724435286c89372675f2469372635f4e356c8b4a0724e286c8b4ae684e356c8b4a1883d356c8b49388573d6cfc093724e356c8b4937258356c8b49372672a6c8b4a47241356c8b49357544e6b29372704e356c893725f3d356c8b4937c4e266c8b493725e356c8b495724e356c8b4937247356c8b4a07c4e286c8b493724e376c8b49d724e286c8b493724e2c6c8b4a17241356c8b4937f4e266c8b49b724e286c8c0ae724e356c8937248352d6c8b4937c5e356c8a6937244356c8c0ae684e356
  | 5, 4 => 0xc8b493724e126c8b4934e3d2b6cdbd93724e356c8b493724e366b193724e35346c8b493723f356c8b493744e356c8b4937f544e6c8b4937267246c8b489724e356c8b4ae7a4e356b19372714e356c8b4937251356c8b4724e35176c8b493724f356c9b593724e356c8b4937c4e356c8a693724e2b6
  | 6, 0 => 0xcec8b4937267357c8b493724e352e7c8b4937a724e357c8b4938e724e357c8b493724e3b357c8b4ae934e3d357c8b49372673524700c8c78b724e35600c8b4937235156c8b493724e35337c8b493724a3d357c8b49372604e357c8b493724e35237d2b4b193724e357c8b4ac93724e357c8b493724e35227c8b493724e35247c8b49379724e357c8b493725e35287c8bc93724e352d7c8b49391724e3570093724e3501006b4aeaa93724e357c8b493726e4e35700c8bb93724e35600cdb493724e356c8b493724e3505700c8b4a8724e356c8b4937e724e357c8b4724e4135287c8b493724e4c357c8bf93724e46357
  | 6, 1 => 0xceb493724a356c8b493724e35327c8b4ae937244357d2c8b4ae724e35700c8b493883d356c8b493724e35147c8b49390724e357c8c6b493724e357c8b4ab93724e35700b493724e1e00600c8b493544e356c8b4937c4e3528700c8a693724e35600b49f93724e356c8b48f724e35287c8b493724e49357c8b4a593724e35700c89383724e35600c8b44e350e08600c8b4937261356d3b493724e4a35700d0b493724e356c8b493724e35207c8b493724e35097c8b493724e28267c8b4ae724e35287c8b49493724e357c8b493724e350d7c8b49387724e357c8b49392724e357c8b493726d4e357c8b493724e4d357
  | 6, 2 => 0xc89372675f4e357c8c3b493724e35700c8b4725b4e35600d1b493704e356c8b4934e3d35267c8b493724e35217c8b49388724e357c8b493724e351b700b4724e3508006c8bd93724e3d357c8b49372504e357ceb4938f724e357c8b493724e35277c8b49693724e357c8b493726f4e35700b7b493724e356c8b493724e35107c8b49372594e35700c8b490724e356c8b4a4724e41357c8b49381724e357c8b493725b4e357c8b493724e40357c8b493724e35287c8b4937f72674e7c8b49388723d357c8b493725e4e357c8b49372544e35700c893724e35016c8b4b093724e357c8b4937d724e357c8b493724e35067
  | 6, 3 => 0xc8b493724c356c8b4a493724e35700c8b493721e156c8b49893724e357c8b49386724e357c8b49e93724e35700c1b493724e356c9b493724e35247c8b49372674e357c8c793724e46357c8b493724e350a7c8b4af93724e357c8b49372674e247c8b4a193724e357c8b493724e35167c8b49d93724e357c8b493724e35047c8beb493724e357c8b493726a4e357c8b493724e35087c8b49b93724e35700c8b4937244356c8b4a293724e357c8b4ae93724e2b7c8b49372673d357d1b49372704e357c8b4aea4724e35700b4934e350e00600c89372351501600c9b493724e356c8b493724e3d35700c8b493724e1e6
  | 6, 4 => 0xc8b4a493724135700c8b4723515086c8b49372614e357c8b49372674e287c8b493724e35137c8b493724e350e7c8b493724e3a357c8b493724e350f7c8b493724e3511700c8b493724e2b6c8b493724e41357c8b493724e350b7c8b493724e351d7c8b493724e35257c8b493724e35157c8b49372524e357c8b4ae937f4e35700c8b4934e350e6c8b493724e35037c8b493724e42357c8b4a093724e357c8938883724e35700c8b693724e356c8b4a493726735700c8b4a1724e356d2b4938f724e35700d3b193724e356ccb49372704e357c8b49372413d35700c8b49372574e6c8b493724e351e700c8b4724e35086
  | 6, 5 => 0xc8bfb193724e357c8b4937f4e3526700c893725f4e356c8b49372534e357c8b493724e3c35700c8b4a0724e286c8c09372684e35700c8b4ae684e356c8b493724e35187c8b493724e351f7b4a09f93724e357c8b493724e352b700c8c093724e356c8b4a393724e357d1b493724e3530700c8b4a47241356c8b4937f724e26700ccb493724e306c8b493724e4b357c8b49373724e357c8b49377724e357d3b4938f724e35700c8b493725e356c8b4ae93724e357c8b4937b724e357c8b49367544e357c8b4a093724e28700c8b49335150e6c8b4ae93684e357c8b493884e3d35700c8b4937f4e266c8b49372574e357
  | 6, 6 => 0xc8b9b493724e35700c8b4934e1e0e6c8b49372684e357c8b49380724e357c8b493724e35267c8b49382724e357c8b4a1724e3d357c8b4a0724e35287c8b49372574e3d700c8b493726724600c8b493724e35600c8b4724e1e086c8b493724e35347c8b493724e44357c8b4937c724e357c8b49372714e357c8b472675b4e357c8b493724e35077c8b493724e350c7c8b49376724e357c8b493724e352a7c8b493725c4e357c8b49a93724e357c8b493724e35027c8b4ae72684e357c8b4937f724e357c8b693724e35287c8b493724e3519700c8b4937c4e356c8b49372694e357c8b4938a724e357c8b493724e38357
  | 7, 0 => 0xc8b493724e3526700c8b493724e356c8b4937f724e357c8b4938f724e357c8b4ae93724e357c8b493724e350e7c8b493724e41357c8b493724e3515700c8b4934e350e6c8b4a093724e357c8b493724e352d7c8b493724e351e700c8b4724e35086d3c8b493724e357c8b4a493724e357c8b49372674e357c8b493724e35087c8b493724e3d35700c8b493724e1e6c8b49388724e357c8b493724e35007d2c8b493724e357c8b4b193724e357c8b493724e35287c8b493726c4e35700c893724e35016c8bcb493724e357c8b493724e4a357c8c5b493724e357cec8b493724e35700c8b4937235156c8b493724e35247
  | 7, 1 => 0xc8b49372684e357
  | 8, 0 => 0xc8b493724e356
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xeef2c5acaff26495
  | 3, 0 => 0xccfd32b5accbedb25302a51b4e1077bf
  | 4, 0 => 0xfe4fab6bfac0ad6bf120b845f013fc13d9cac6edd4e407b7c5291f6dc18c0bacbbfeaea294455f508d6eb00a8ad65abb8a562de0853e9dea7f85302d7e8a51a67c1052a66f382c474d659b8440555dfc3c24b0b83447bdd93075e3672fc019a02d66cb7b2796a892202d2cfe177c24530a6196ba0644140f04426d54
  | 5, 0 => 0x6bd167a868d84e48686e7cea6858d999674934b6650d588d63f574225f9232a35e53fb0c5aec1bde5ada483f59989d71598e7049569a538d5490f65a4fa4b1bd4efc7ed149c0ab33474058ed44f1bcde4457ef3e43c7a0c44317c5f0425541574213fb6e3de6401e3cc349b93c4157893acd03de2ecac6282b81cba02b779e7829b938d428f5f887266bcc382440d5182422ce6a228031ae22276df92208dd1a21913a0520ab8fe520a2b2961e5bc0dd1d12296d1cb43f2d1c1f0a2318c0a89018919b68161771da11dcbfbb11b887d71156e1bc11475c480facb3cc0f56f3170e15b94b0cb6320d06db49b304cb996d0499a0cb029eab570286909b00a1f9c8
  | 5, 1 => 0xd2cec4f0d2b4e2ecd2311561d0ea3e0bce4ec7e5ce1bc55ccb211e44c8912337c3beaca8c3021721c2be03f9c15027adc10f8ab3c06b84f8bfb34ac9bc435d78ba60d1dbba53e21dba47814cb7960aefb674100bb47fbab0b2f0567eb29d5047b1f5ae33ad013c87ac760208a4e66203a3e9a462a2ac2ccca250d0cf9e732cdc9dd0edf19ce0a0e09c46b83a9b16f90b99d610cb98ce2a2b975330049564917394846da093b72d159364f9629272c6ee9267412f91cee6c391b9c8be8faeb55e8d86b7d58967da5d86c49bc78624f82e8538eb8f849563ce7ce1e2e17ca5f14f7c9085e37b596027792b0e8f786041d67835de0077d9563b77d37ac07236dc3a
  | 5, 2 => 0xfbd708c0f9a22096f995a337f96d8212f586915cf36ef053f2c77b65f0dc3b9cefabaa76ef14a3c7ec6c79feeb83aeaee77a663fdcfac3ccdb690783d942edf5d7f9c7fdd6592367
  | 6, 0 => 0x3539a7093411cf6b32d8b8863058fce62ecac6282eb6289e2d9fb5402d22eade2c48308d2b862b142b779e78296023372919ffd5286101a5282e7857281eae95281bb13325e40fb324a5767f240ff03523f5b73e23eea4b423c45027237f80f3236ee26622faaea522f24b18227ab9b2227990fd212e16011fcb35da1ecbbe501db02b811b5e6d211b2931cf1a728e0b19992de31663674215ef509b150586271362fa7c13187bc31284f9e80fd859330f48b5ec0e34d0cf0d1cbd9d0cfe4fee0cefe9c90c1a782c0bba3d570b10e4040abc543e0ab03b9709b2f64609a12c7807b354f006578c4505fcac1303c673b603a35d590395d94c0327e35d00a3bc5a
  | 6, 1 => 0x811a224e808f4afe8041276a7e832c367e8260917ce380927cb415817b983a5f7aaea52f79cfc4937307da7572b265a071b96b8571756e7e6fff59976fdb358a6e5a6fe16dbf76636afe0f5a6abdfa626960e11468d84e4868440def66e10b1e6611f1c465ca661c6282211b609d0e645f6b37ed5e49cde45d128af25c7faa3c5bed38c45aa64b75598e7049551ad82e550dad0754f0091e541707815307bb3f51b6e7195050a1e44f47d5b04efb6c034d7f52974bbeb15c474e533946c70034469487e945eef3ef4592211f431d4bc242947e27419c046a41670dbd4107d888401342533f7a54163c61a32c3c272c663ba9babf3b51cf553a22940736eb7593
  | 6, 2 => 0xd3a14539d344e2acd0e010e3cfa739f2cf9f8124ce1bc55ccd2fe4adcb211e44c9e893c2c480f836c3c628bfc3244705c2f38be6c2bc1813c2362576c10f8ab3bdb0ca75bd92b21cbcca4756bcbd5b30bbb2f9c5bba9bb29ba53e21db9a1e78cb692f57eb684c659b629597db5580abab32eb265b0d88737ad013c87aad909f3a91d1ed4a671e36fa61db144a5d15a44a3f9d106a2461b7a9f3a29c09e18a21c9d8792829ce0a0e09a3d1233998d69fa9854aaeb963883fd9570bb8b95231b67949a9ce791968d8c8f6cd8948d68d5958b06a4688a5999e689de918b898eb1d08967da5d88b0ce1d8784566c876a98e785a05ec8849563ce82c3506182b06641
  | 6, 3 => 0xffed2374fe74ba7af9ddd615f93803aff84c2d51f8012445f6d8e801f45f6b81f2067172efabaa76efa17d4eef8e932fef614ec5eae60f57e8a955ebe55e6c17e49b982ae45a5eece226a750e151a343de946700de7c1911ddc1ca9edd2167b0dbd0ac32db49c097db44ecc5d9360f9bd7f9c7fdd6054efbd50839f5d3afe6cd
  | 7, 0 => 0xf9ddd615f84c2d51efa17d4edb49c097bed5b13eb9a1e78ca2461b7a9a3d12339570bb8b91968d8c8b06a4688782eb1a82c3506182b06641815f13d5808f4afe7aaea52f6abdfa625d128af25c7faa3c5417078153918ac24e6626c94459b3f04107d8883e738ef73ba9babf2cd8dda72721ad531813c59814b0c4af1362fa7c0cefe9c9
  | 8, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0x5ba9ee9f576a5d275713dfdd51d46e9b4fc1dd4f4f3a99b64f1b0fbf4caba18a4af53f2d47a42dc346c700344592211f4377bf0442662b0a41fdfc443e9f34ce3d3ef63d3bf2c0c53bcb138b3aec43893ad8936c38ed5b5a37ead7cd37d5f79d375812cb35a1cff934aefc8f326d4fa32e94ecd22e1dd53c299f7a172919ffd528b77791286101a527cf95c225e40fb3240ff03523eea4b422ceb16b225b11d71ee8c6211db43cec1a3c545e193bb0c6176b637416092975138355ed1172df8d113fdd1310d2aad80f6d3dfe0bfba6ca0b8d4ce60abb7d6007b354f00705bcdc06a5dcaf0678be3006578c45054e83ca04f1abf0044f3a9a03c673b603296ca5
  | 5, 1 => 0xefa17d4ee7d3a043d0e010e3cae2410ccad1e39bc9f8db9cc810c5adc7a5cce5c2f38be6c0e0d2c9c0711028bbc9fb3bb97208ffb409a2c5b0452eb6ac4bee40aab748e0aab657baa838a5b8a406e1a39f0b42eb9ed542e99eb7c10a9ea9af0e9af28b0997d031459011baa28f4dff3a8e0a77cd8a88845c89de918b823ea7c8811a224e8062f21b7dee2c397cb4158177a1594975df8419756d6f27729d029b6f648c3e6f4340bd6bb1edd96a58be5866f3816261d05f586172e3d25e49cde45d9ebb265c6556985bcde43b
  | 6, 0 => 0x72c0b65d70df00496814ce7e67e6d614678fbd66668ffec563d387c95d253cfa5636495353918ac25298855f527c3eb8514beb6b5099fd2e4f94316e4f9131484e6626c94e4911e44cbcdbe848d2d717462298c04459b3f040cc0a183ff3b0c23e738ef73c46a09c39aeb8e8383f62ba36bd029f358cc698356fbc12354c772933693bf73132d0342f7c8d622cd8dda72c79dc412a1f679829dd68022880cba527ddff6e2721ad5325c56f60244404ce23a270e6235d3e372291ba4d20875f1a1d3f22fa1c6de3081966636f182c9dbb1813c59814db623014b0c4af131bf36712b8c9db12b537ef11c9092c119da21d0bae98a50684d54b0622d9a504ed0cbf
  | 6, 1 => 0xdf8d7722dbbe23a5da8ba4d8d6ee0c7ad49c18a4d2d78723d1a59703cf3b72c2ce61ee99c15cbc5fbed5b13eb9f7fe08b8d83150b3a49f9cb0177bebaf5378cdaf11787aa320f671a259229da20e1cdea0f9aeb49b4118e195359a83921495bd8dc195ce8ab70a5489c82b0087c3bb4d8782eb1a83fe608d83e0393983affe0381f9c0ec815f13d57e7758527c9cf3557a1c6bc579a122cf781eaa3473122a0e
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x8d1e7781e745324200628afddc5ec20
  | 5, 1 => 0x8c098e318e24e79775d43deff
  | 6, 0 => 0x8952260c04924edd55eedd1274f0e45
  | 6, 1 => 0x8759c24bf081199dba
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 60
  | 8 => 52
  | _ => 0
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 31
  | 5 => 146
  | 6 => 224
  | 7 => 33
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 115
  | 6 => 104
  | _ => 0
def facts : List SliceFact := [(Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 212, 8, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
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
private theorem tagChecked_204 : ∀ i, 204 ≤ i → i < 212 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 204 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 212 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)) (range_split (range_split tagChecked_156 tagChecked_168) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 2 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → dat.check 2 i = true := z2_0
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 31 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 7 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 146 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 146 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144))))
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
private theorem z6_216 : ∀ i, 216 ≤ i → i < 224 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 216 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 224 → dat.check 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 (range_split z6_84 z6_96)))) (range_split (range_split (range_split z6_108 z6_120) (range_split z6_132 (range_split z6_144 z6_156))) (range_split (range_split z6_168 z6_180) (range_split z6_192 (range_split z6_204 z6_216)))))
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
private theorem z7_24 : ∀ i, 24 ≤ i → i < 33 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 9 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → dat.check 7 i = true := (range_split z7_0 (range_split z7_12 z7_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true := z8_0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, dat.check s i = true := by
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
end Restriction7
namespace Restriction8
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeee00000eac00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (21, 53), (24, 25), (26, 27), (26, 30), (26, 58),
  (28, 29), (28, 30), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (56, 57), (56, 58),
  (60, 61), (60, 62), (16, 22), (16, 23), (16, 25), (16, 27), (16, 29), (16, 30), (16, 53), (16, 54), (16, 55), (16, 57),
  (16, 58), (16, 59), (16, 61), (16, 62), (17, 63), (18, 63), (19, 63), (20, 63), (21, 63), (24, 63), (26, 63), (28, 63),
  (49, 63), (50, 63), (51, 63), (52, 63), (56, 63), (60, 63), (16, 63)]
def dictW : Nat → Nat
  | 0 => 0xaa000000aa000000a0a00000a0a000008888000088880000555500005555000033330000333300000f0f00000f0f000000ff000000ff000000000000ffff0000
  | 1 => 0xcccc000000000000ccc00000ccc00000cc000000cc000000c0c00000c0c00000aaaa0000aaaa0000aaaa0000aa000000aaaa000000000000aaa00000aaa00000
  | 2 => 0xeeee0000aaaa0000eeee000000000000eecc0000eecc0000ee000000ee000000eaea0000eaea0000e0e00000e0e00000cccc0000cccc0000cccc0000c0c00000
  | 3 => 0xfafa0000fafa0000faf00000faf00000f0f00000f0f00000f0f00000c0c00000f0f0000000000000f0000000f0000000eeee0000eeee0000eeee0000cccc0000
  | 4 => 0xffc00000ffc00000ffaa0000ffaa0000ffaa000000000000ff000000ff000000ff000000aa000000ff00000000000000fcfc0000fcfc0000fcfc000000000000
  | 5 => 0xffff0000aa000000ffff000088880000ffff000000000000fff00000fff00000fff00000ff000000fff00000f0f00000fff0000000000000ffcc0000ffcc0000
  | 6 => 0xffff0000ff000000ffff0000f0f00000ffff0000f0000000ffff0000cccc0000ffff0000c0c00000ffff0000aaaa0000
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
  | 2, 0 => 0xa9128e37583ad02ce47173
  | 3, 0 => 0x91c3cb48dd449495d4474d2b44b4c24758489d44a4d6a44b4cec44b4ca4757492030b4ba4759491b40b4
  | 4, 0 => 0xce47512d6d8dd44b5b64751216d91d40b5b667511d6d91e44b591d5912d7091d4495b647512d6d91f4465be47512d6d91d60b5b6484c2d6d91d6455b6474e2d6d91244b5b6a9112d7191d44b5b6c6912d6da1d34b5b64751296d91d4d15b6b7512d6e91d44b5d246d12d6d91d5d15b647112d6591d44b5b677512d6d75444b5ca474f2d7589d44b5
  | 4, 1 => 0x2481d44b5a647512d6d91d54b5
  | 5, 0 => 0xb647512c36b6891d44b6c2d91d44b6b647512c5602d7512c15b647512c66b647512c9602d91d44b5b6c91d44b6b6475944b6b6475134b6b647512c460247512c05b647512c06b6485d44b6cad91d44b602d91d4445b647512c26b647512c16b6691d44b6b6475a44b6b647513cb602d9112c25b647512c76b6489d44b6b647dd44b6d2d91d44b6b6475130b602d91d2c35b6475b44b6d6d91d44b6
  | 6, 0 => 0x2d91d44b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xdbcbba44b22387927a862c9508d5917b
  | 3, 0 => 0xf82a1d5ed79bf778d5465a24c1bc6cd9b5f1dd80787fecc26ed98be13d1c09103a20c3532aadd9901d1328751b8bc311
  | 4, 0 => 0xfe34a458fc2386cdf439f05df22abfa1ecf01cb3e520b7fce3d91fe5e3074b6ade2f2dbadbb92704db6a4d66ced60846c2fec37ac0018628b9f5dfaea9e2f4c0a8bbb9d69f979a5a9f2587df9ad784ce997d60d992f703b274fd2b676df12a64671138f4670b777e643595b762c20355583dfe0949a931203bce1b013acdf66d3a11cde629754f360b8dbe5f
  | 5, 0 => 0xff0a1d72f563715ef0be72a1efde2718e044df3ae00058eadf6e4f94ced60846ce207053cc856c63cb7c13cdc9c072b1b463b5f98a0ece427d69bf887af462f8797f1e716f2ceff568c0b399498f0c474805ba43479289ec434fa5b6410b7008378bb74c2df311552b0f60291bbd04dc0a79a05308110dfa00fefc01
  | 6, 0 => 0xced60846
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
end Restriction8
namespace Restriction9
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeee00000eae00000eee00000eac00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174703306882224190799899808235520, 21, 85)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeee0eae000000000eee0eac000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 8 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeee0eac0eac0eac0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18446462603027742720, 37, 53)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0x200020002000200020002000200020
def goal : Nat := 0x200020002000000020000000000000
def roots : List Nat := [340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (21, 53), (21, 85), (37, 53), (37, 101), (69, 85), (69, 101), (5, 53), (5, 85), (5, 101), (21, 117), (37, 117), (69, 117),
  (5, 117)]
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
end Restriction12
namespace Restriction13
def dom : Nat := 0x20202020202020202020202020202020
def goal : Nat := 0x20202020202020002020200020002000
def roots : List Nat := [338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(42535944912128296218691764462974672896, 5, 13)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0x22222222222222222222222222222222
def goal : Nat := 0x22202220222022002220220022002200
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(42702100946941297375796029167908167712, 49, 53)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa0aaa0aaa0aa80aaa0aa80aa80aa80
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(181483929024500513847133123963609712776, 5, 7)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0x33333333333333333333333333333333
def goal : Nat := 0x22202220222022002220220022002200
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982256125128461783280990902428194, 8, 9)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e0e0e0e0e0c0e0e0e0c0e0c0e0c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction15.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal : Nat := 0xe000e000e000c000e000c000c000c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction16.lower
end Restriction18
namespace Restriction19
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeae00000eac00000eac00000eac0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364474373467013120, 69, 101)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeae0eac000000000eac0eac0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction19.lower
end Restriction20
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeee0eae0eae0eac0eee0eac0eac0eac0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 9), (2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 13), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14),
  (17, 25), (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (21, 53), (21, 85), (24, 25), (26, 27), (26, 30),
  (26, 58), (28, 29), (28, 30), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 53), (37, 101),
  (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59),
  (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62), (65, 73), (66, 70), (67, 71), (67, 75), (68, 70), (69, 71),
  (69, 77), (69, 85), (69, 101), (72, 73), (74, 75), (74, 78), (76, 77), (76, 78), (81, 85), (81, 89), (82, 86), (83, 87),
  (83, 91), (84, 85), (84, 86), (88, 89), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94), (97, 101), (97, 105), (98, 102),
  (99, 103), (99, 107), (100, 101), (100, 102), (104, 105), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (113, 117), (113, 121),
  (114, 118), (114, 122), (115, 119), (115, 123), (116, 117), (116, 118), (120, 121), (120, 122), (124, 125), (124, 126), (0, 6), (0, 7),
  (0, 9), (0, 11), (0, 13), (0, 14), (0, 22), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (0, 38), (0, 39),
  (0, 41), (0, 43), (0, 45), (0, 46), (0, 53), (0, 54), (0, 55), (0, 57), (0, 58), (0, 59), (0, 61), (0, 62),
  (0, 70), (0, 71), (0, 73), (0, 75), (0, 77), (0, 78), (0, 85), (0, 86), (0, 87), (0, 89), (0, 91), (0, 93),
  (0, 94), (0, 101), (0, 102), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 117), (0, 118), (0, 119), (0, 121),
  (0, 122), (0, 123), (0, 125), (0, 126), (1, 127), (2, 127), (3, 127), (4, 127), (5, 127), (8, 127), (10, 127), (12, 127),
  (17, 127), (18, 127), (19, 127), (20, 127), (21, 127), (24, 127), (26, 127), (28, 127), (33, 127), (34, 127), (35, 127), (36, 127),
  (37, 127), (40, 127), (42, 127), (44, 127), (49, 127), (50, 127), (51, 127), (52, 127), (56, 127), (60, 127), (65, 127), (66, 127),
  (67, 127), (68, 127), (69, 127), (72, 127), (74, 127), (76, 127), (81, 127), (82, 127), (83, 127), (84, 127), (88, 127), (90, 127),
  (92, 127), (97, 127), (98, 127), (99, 127), (100, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (115, 127), (116, 127),
  (120, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xf000f000f000f00ff00ff00ff00ff0000ffffffffffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f00000f0f0f0f0f0f00000aaaaaaaaaaaa0000aaaaaaaaaaaa00003333333333330000333333333333000000ff00ff00ff000000ff00ff00ff00000000ffffffff00000000ffffffff
  | 1 => 0x333333003333330033333300333333003300ff003300ff003300ff003300ff00330033003300330033003300330033003300330033003300000000000000000030003000300030003000300030003000220022002200220022002200220022000f000fffffffff000f000fffffffff000f000f00ff00ff000f000f00ff00ff
  | 2 => 0xaa00aa00aa00aa000000000000000000a000a000a000a000a000a000a000a000770077007700770077007700770077005f005f005f005f005f005f005f005f0055ffff0055ffff0055ffff0055ffff005500ff005500ff005500ff005500ff005500550055005500ff00ff00ff00ff003f003f003f003f003f003f003f003f
  | 3 => 0xfc00fc00fc00fc00cc00cc00cc00cc00fa00fa00fa00fa00fa00fa00fa00fa00f000f000f000f000f000f000f000f000f000f000f000f0000000000000000000ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa
  | 4 => 0x303ffff0303ffff0303ffff0303ffff030303033333333303030303333333330303030303030303333333333333333300ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff00ff0000000000ff00ff0000000000ff000000ff000000ff000000ff000000fc00fc00fc00fc00fc00fc00fc00fc
  | 5 => 0x11113333111133331111333311113333111111111111111133333333333333330f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa03330333033303330333033303330333
  | 6 => 0x303030303030303000000000000000002222222222222222222222222222222222222222222222220000000000000000202020202020202020202020202020201f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f13131313131313131313131313131313113311331133113311331133113311331111ffff1111ffff1111ffff1111ffff
  | 7 => 0x3333000033330000333300003333000033303330333033303330333033303330333033303330333033003300330033003322332233223322332233223322332233223322332233223300330033003300330033003300330033003300330033003232323232323232323232323232323230303030303030303030303030303030
  | 8 => 0x55775577557755775577557755775577555f555f555f555f555f555f555f555f5555ffff5555ffff5555ffff5555ffff555555555555555555555555555555555050f0f05050f0f05050f0f05050f0f0333333333333333333333333333333333333333333333333000000000000000033333333000000003333333300000000
  | 9 => 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88888888ffffffff88888888ffffffff8888888888888888888888888888888888808880888088808880888088808880808080808080808080808080808080805f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a57575757575757575757575757575757
  | 10 => 0xa888a888a888a888a888a888a888a888a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000a0a0a0a000000000a0a0a0a000000000a0a00000a0a00000a0a00000a0a00000a080a080a080a080a080a080a080a080a000a000a000a000a000a000a000a0008f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f
  | 11 => 0xaa00aa00ffffffffaa00aa00ffffffffaa00aa00aa00aa00aa00aa00aa00aa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88888888888888888a8a8a8a8a8a8a8a80000000000000000a8a8a0a0a8a8a0a08888000088880000a8a88888a8a88888a8a88888a8a88888a8a0a8a0a8a0a8a08800880088008800
  | 12 => 0xaaa0aa00aaa0aa00aaa0aa00aaa0aa00aaa00000aaa00000aaa00000aaa00000aa88aa88aa88aa88aa88aa88aa88aa88aa88aa00aa88aa00aa88aa00aa88aa00aa888888aa888888aa888888aa888888aa80aa80aa80aa80aa80aa80aa80aa80aa20aa20aa20aa20aa20aa20aa20aa20aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
  | 13 => 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa000000000000aaaa000000000000aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aa88aa88aa88aa88aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aa00aa00aaa0aaa0aaa0aaa00000000000000000aaa0aaa0a0a0a0a0aa00aa0000000000
  | 14 => 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaa000000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaa0aaa0aaa0aaaaaa00aa00aa00aaaaaa00aa00aa00aaaaaa00aa00aa00aaaaa0a0a0a0a0a0aaaa000000000000aaaa888888888888aaaa888888888888
  | 15 => 0xaf00af00af00af00af00af00af00af00aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000aaaaaaaaaaaaaaaaaaa0aa00aa00aa00aaaaaaaaaaaaaaaaaa88aa88aa88aa88aaaaaaaaaaaaaaaaaa80aa80aa80aa80aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 16 => 0xc0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0c0c0c0ffffffffc0c0c0c0ffffffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0afafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0fafafafaf00000000afafafaf00000000afaf0f0fafaf0f0fafaf0f0fafaf0f0faf0faf0faf0faf0faf0faf0faf0faf0f
  | 17 => 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc8c0c0ccc8c0c0ccc8c0c0ccc8c0c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc00cc00cc00cc00cc88cc88cc88cc88cc00cc00cc00cc00cc33cc33cc33cc33cc33cc33cc33cc33cc00cc00cc00cc00cc00cc00cc00cc00c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
  | 18 => 0xccffccffccffccffccccccccccccccccccffccffccccccccccffccffccccccccccfcccfcccfcccfcccfcccfcccfcccfccceecceecceecceecceecceecceecceecccccccccccccccccccccccccccccccccccccccc00000000cccccccc00000000ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0cccc0000cccc0000cccc0000cccc0000
  | 19 => 0xdddddddddddddddddddddddddddddddddddddddd55555555dddddddd55555555dd55dd55dd55dd55dd55dd55dd55dd55d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f
  | 20 => 0xe0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e000000000e0e0e0e000000000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0a0a0e0e0a0a0c0c00000c0c00000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0a0e0a0e0a0e0a0c000c000c000c000e000e000e000e000e000e000e000e000dfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdf
  | 21 => 0xeae0eae0eae0eae0eae0eae0eae0eae0eae0eae0eae0eae0c0c0c0c0c0c0c0c0eae0eae0eae0eae0aa00aa00aa00aa00eae0eae0eae0eae00000000000000000eac0eac0eac0eac0eac0eac0eac0eac0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e00000000000000000
  | 22 => 0xececccccececccccececccccececccccececa0a0ececa0a0ececa0a0ececa0a0ecec0000ecec0000ecec0000ecec0000eccceccceccceccceccceccceccceccceca0eca0eca0eca0eca0eca0eca0eca0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeac0c0eaeac0c0eaeac0c0eaeac0c0
  | 23 => 0xeeaacc00eeaacc00eeaacc00eeaacc00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00cc00cc00ececececececececececececececececececececececececccccccccccccccccecececececececec0000000000000000ececececccccccccececececccccccccecececec00000000ecececec00000000
  | 24 => 0xeee0eee0eee0eee0ee00ee00ee00ee00eee0eee0eee0eee0ccc0ccc0ccc0ccc0eeceeeceeeceeeceeeceeeceeeceeeceeecceecceecceecceecceecceecceecceecceecc00000000eecceecc00000000eeccaa00eeccaa00eeccaa00eeccaa00eec0eec0eec0eec0eec0eec0eec0eec0eeaaeeaaeeaaeeaacc00cc00cc00cc00
  | 25 => 0xeeeeaaaacccc0000eeeeaaaacccc0000eeee0000eeee0000eeee0000eeee0000eeee0000eeee0000cccc0000cccc0000eeeceeeceeeceeeceeeceeeceeeceeeceeeceeeceeeceeeceecceecceecceecceeeceeeceeeceeeccccccccccccccccceeec0000eeec0000eeec0000eeec0000eee0eee0eee0eee0eee0eee0eee0eee0
  | 26 => 0xeeeeeeeeeeeecccceeeecccccccccccceeeeeeeecccccccceeeeeeeecccccccceeeeeeeeaaaaaaaacccccccc00000000eeeeeeee00000000eeeeeeee00000000eeeeeecceecceecceeeeeecceecceecceeeecccceeeecccceeeecccceeeecccceeeecccccccccccceeeecccccccccccceeeeaaaaeeeeaaaacccc0000cccc0000
  | 27 => 0xf000fffff000fffff000fffff000fffff000f000f000f000f000f000f000f000efefefefefefefefcfcfcfcfcfcfcfcfeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecceecceecceecceeeeeeeeeeeeeeeeeec0eec0eec0eec0eeeeeeeeeeeeeeeeee00ee00ee00ee00eeeeeeeeeeeeeeeecccccccccccccccc
  | 28 => 0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f000f000f0a0f0a0f0a0f0a00000000000000000f0a0f0a0f000f000f0a0f0a0f000f000f0a0f0a0a0a0a0a0f000f00000000000f080f080f080f080f080f080f080f080f050f050f050f050f050f050f050f050
  | 29 => 0xf0f0a0a0a0a0a0a0f0f0000000000000f0f00000f0f00000f0f00000f0f00000f0f0000000000000f0f0000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f0c0f0c0f000f000f0c0f000f0c0f000f0c0f000f0c0f000
  | 30 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0000000000000f0f0f0f000000000f0f0f0f000000000f0f0f000f000f000f0f0f000f000f000f0f0e0e0e0e0e0e0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0
  | 31 => 0xf5f55555f5f55555f5f55555f5f55555f555f555f555f555f555f555f555f555f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0e0e0c0c0c0c0c0c0f0f0f0f0f0f0f0f0e0c0e0c0e0c0e0c0
  | 32 => 0xfaaafaaafaaafaaaf000f000f000f000faaafaaaf000f000faaafaaaf000f000f8f8f8f8f8f8f8f88888888888888888f8f88888f8f88888f8f88888f8f88888f888f888f888f888f888f888f888f888f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f55555555555555555f5f5f5f500000000f5f5f5f500000000
  | 33 => 0xfafaaaaaaaaaaaaaf0f0000000000000fafa0000fafa0000fafa0000fafa0000faf8faf8faf8faf8aa88aa88aa88aa88faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0faf0aa00aa00aa00aa00faf0aa00faf0aa00faf0aa00faf0aa00faeafaeafaeafaeaf0c0f0c0f0c0f0c0fac8fac8fac8fac8fac8fac8fac8fac8
  | 34 => 0xfca8fca8fca8fca8fc00fc00fc00fc00fca8fca8fca8fca8cc88cc88cc88cc88fc00fc00fc00fc00cc00cc00cc00cc00fafafafafafafafafafafafafafafafafafafafaaaaaaaaafafafafaaaaaaaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f0f0aaaa000000000000fafaaaaaf0f00000fafaaaaaf0f00000
  | 35 => 0xfcfc0000fcfc0000fcfc0000fcfc0000fcf0fcf0fcf0fcf0cc00cc00cc00cc00fcf0fcf0cc00cc00fcf0fcf0cc00cc00fcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccf000f000fcccfcccf000f000fca8fca8fca8fca8fca8fca8fca8fca8
  | 36 => 0xfcfcfcfcf0f0f0f0cccccccc00000000fcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfc00000000fcfcfcfc00000000fcfcfcfc00000000cccccccc00000000fcfcf0f0fcfcf0f0cccc0000cccc0000fcfcccccfcfcccccfcfcccccfcfcccccfcfcccccf0f00000fcfcccccf0f00000fcfcccccccccccccfcfccccccccccccc
  | 37 => 0xfefc0000fefc0000fefc0000fefc0000feeefeeefeeefeeefcccfcccfcccfcccfeeefeeef000f000feeefeeef000f000fe00fe00fe00fe00ee00ee00ee00ee00fe00aa00fe00aa00fe00aa00fe00aa00fdfdfdfdfdfdfdfdddddddddddddddddfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccccccccccccccc
  | 38 => 0xfefef0f0fefef0f0fefef0f0fefef0f0fefeccccfefeccccfefeccccfefeccccfefe0000fefe0000fcfc0000fcfc0000fefe0000f0f00000fefe0000f0f00000fefe0000aaaa0000fefe0000aaaa0000fefcfefcfefcfefcfefcfefcfefcfefcfefcfefcfefcfefceecceecceecceeccfefcfefcaa00aa00fefcfefcaa00aa00
  | 39 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000ff00ff0000000000ff00aa00aa00aa00ff00aa00aa00aa00ff000000ff000000ff000000ff000000fefefefefefefefefcfcfcfcfcfcfcfcfefefefefefefefeeeeeeeeeeeeeeeeefefefefeaaaaaaaafefefefeaaaaaaaafefefefe00000000eeeeeeee00000000
  | 40 => 0xff55ff55ff55ff55ff55ff55ff55ff55ff555555ff555555ff555555ff555555ff33ff33ff33ff33ff00ff00ff00ff00ff33ff00ff33ff00ff33ff00ff33ff00ff30ff30ff30ff30ff30ff30ff30ff30ff22ff22ff22ff22ff22ff22ff22ff22ff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f
  | 41 => 0xffa0ffa000000000ffa0ffa000000000ffa0ff00ffa0ff00ffa0ff00ffa0ff00ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ffa00000ffa00000ffa00000ffa00000ff88ff88ff88ff88ff88ff88ff88ff88ff88ff8888888888ff88ff8888888888ff80ff80ff80ff80ff80ff80ff80ff80ff5fff5fff5fff5fff5fff5fff5fff5f
  | 42 => 0xffaaaaaaff000000ffaaaaaaff000000ffaa0000ffaa0000ffaa0000ffaa0000ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ff88ff88ff88ff88ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ff00ff00ffa0ffa0ffa0ffa00000000000000000ffa0ffa0ff00ff00ffa0ffa0ff00ff00
  | 43 => 0xffaaffaaffaaffaaff00ff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffaaffaaaaaaaaaaff00ff0000000000ffaaffaa00000000ffaaffaa00000000ffaaffaa00000000ff00ff0000000000ffaaff00ffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ffaaff00ff00ff00ffaaaaaaffaaaaaaff000000ff000000
  | 44 => 0xffccff00ffccff00ffccff00ffccff00ffccccccff000000ffccccccff000000ffcc0000ffcc0000ffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ffc0ffc000000000ffc0ffc000000000ffafffafffafffafff0fff0fff0fff0fffaaffaaffaaffaaffaaffaaffaaffaa
  | 45 => 0xffe00000ffe00000ffe00000ffe00000ffddffddffddffddffddffddffddffddffd0ffd0ffd0ffd0ffd0ffd0ffd0ffd0ffcfffcfffcfffcfffcfffcfffcfffcfffccffccffccffccffccffccffccffccffccffccff00ff00ffccffccff00ff00ffccffccccccccccffccffccccccccccffccffcc00000000ffccffcc00000000
  | 46 => 0xffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffeaffc0ffc0ffc0ffc0ffeaffea00000000ffeaffea00000000ffeac0c0ffeac0c0ffeac0c0ffeac0c0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffc0ffc0ffc0ffc0ffe0ffe0ffe0ffe0ff00ff00ff00ff00ffe0ffe000000000ffe0ffe000000000
  | 47 => 0xffeeffee00000000ffeeffee00000000ffeeffaaffeeffaaffccff00ffccff00ffeeff00ffeeff00ffeeff00ffeeff00ffeeeeeeffeeeeeeffccccccffccccccffeeccccffeeccccffeeccccffeeccccffeeaaaaffeeaaaaffcc0000ffcc0000ffee0000ffee0000ffee0000ffee0000ffecffecffecffecffecffecffecffec
  | 48 => 0xfff0ff00f0f00000fff0ff00f0f00000fff0f0f0fff0f0f0ff000000ff000000fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffccffccffccffccffeeffeeffccffccffeeffeeffccffccffeeffeeff00ff00ffeeffeeff00ff00ffeeffeeccccccccffeeffeecccccccc
  | 49 => 0xfff0fff0fff0ff00fff0ff00ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0f0f0f0f0ff00ff0000000000fff0fff000000000fff0fff000000000fff0fff000000000ff00ff0000000000fff0ffc0ffc0ffc0fff0ffc0ffc0ffc0fff0ff00fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00fff0ff00ff00ff00
  | 50 => 0xfff8fff8fff8fff8ff88ff88ff88ff88fff88888fff88888fff88888fff88888fff5fff5fff5fff5ff55ff55ff55ff55fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0ffc0ffc0ffc0ffc0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0fff0fff0eec0eec0eec0eec0fff0fff0fff0fff0ccc0ccc0ccc0ccc0
  | 51 => 0xfffafffafffafffaffaaffaaffaaffaafffafffaf0f0f0f0fffafffaf0f0f0f0fffafffaaaaaaaaafffafffaaaaaaaaafffafffa00000000fff0fff000000000fffafffa00000000ffaaffaa00000000fffaff00fffaff00fffaff00fffaff00fffaf0f000000000fffaf0f000000000fffaaaaa00000000fffaaaaa00000000
  | 52 => 0xfffcfffcf0f0f0f0ffccffcc00000000fffcfffcccccccccfffcfffcccccccccfffcfffc00000000fffcfffc00000000fffcfff0fffcfff0ffccff00ffccff00fffcff00fffcff00fffcff00fffcff00fffcccccfffcccccfffcccccfffcccccfffc0000fffc0000fffc0000fffc0000fffafffafffafffafff0fff0fff0fff0
  | 53 => 0xffff555555555555ffff555555555555ffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0000ffff0000ffff0000ffff0000ffff000000000000ffff000000000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcffccffccffccffccfffcfffcffccffccfffcfffcffccffccfffcfffcfcfcfcfcffccffcccccccccc
  | 54 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff000000000000ffffaa88ffffaa88ffffaa88ffffaa88ffffaa00aa00aa00ffffaa00aa00aa00ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0ffffa000ffffa000ffffa000ffffa000ffff888888888888ffff888888888888ffff8080ffff8080ffff8080ffff8080
  | 55 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff000000000000fffff0c0fffff0c0fffff0c0fffff0c0fffff000f000f000fffff000f000f000ffffeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffccccccccccccffffcc00cc00cc00ffffcc00cc00cc00ffffc0c0c0c0c0c0ffffc0c0c0c0c0c0
  | 56 => 0xfffffffff0c0f0c0fffffffff0c0f0c0ffffffffaa88aa88ffffffffaa88aa88ffffffff00000000ffffffff00000000fffffff0fff0fff0ffffff00ff00ff00ffffffccffccffccffffffccffccffccffffffaaffaaffaaffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00fffffcfcfcfcfcfcffffcccccccccccc
  | 57 => 0xffffffffffffffffeecceecceecceeccffffffffffffffffeec0eec0eec0eec0ffffffffffffffffccccccccccccccccffffffffffffffffaa88aa88aa88aa88ffffffffffffffff0000000000000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffff000000000000ffffffffffff00000000000000000000
  | 58 => 0xffffffffffffffffffff000000000000fffffffffffffffffff0ff00ff00ff00ffffffffffffffffffccffccffccffccffffffffffffffffffc0ffc0ffc0ffc0ffffffffffffffffff00ff00ff00ff00fffffffffffffffff0c0f0c0f0c0f0c0ffffffffffffffffeeeecccccccccccc
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x1428a802a2a2a0000000000000000006c0360f680001ed03da0db02cd9b902e6e6e7fffffffffffff000c71e38f3f1000c7e38fc73c600f1e3e00f8f8ffffffffffffffe00007f03f83fe00007fc0ff83fc001fffc000fffffffffffffffffc000001ffffffc0000007ffffff
  | 1 => 0x8e1c3839e3e3e3ffffffffffffff81f807c03e00787f81ff03fe0ff03fffff03fffffffffffffffffff000ffffffffff000ffffffffffe07f01fe07f807ffffffffffffffe001fff0007ffe001fffc0007ff809122600989898000000000000000030c1860c7c00030f861f0c70
  | 2 => 0x102040c10303030000000000000006001800c00f806001f003e00e00408111044444440000000000000003001800c1e100303c20784186387fffe383fffffffffffffffffe07e01fffffffe07e003fffffffc70e3c7c7071f1ffffffffffffffc0fc03e07f07fc0fc00781ff07f
  | 3 => 0x93644dc93723373fffffffffffff861e38c0c79f8861e3f103e39e3247891f247c647ffffffffffffff0c303f818c1ff0c303fe07c41fe489123248c8c8cfffffffffffffe18606303183e218607c40f88388912246400000000000000000000030c0c606307c40000000000000
  | 4 => 0x95fc57f95fe15fffffffffffffff8667ffc0c9fff8667fff0025fff2878a1f287c287ffffffffffffff0cc03f81901ff0cc03fe00481fe50a141478f8f8ffffffffffffffe19806403200241fe07fc0ff83fcf1e3c7cf1f1f1ffffffffffffffc3fc0fe07f07fc3fc0ff81ff07f
  | 5 => 0xa1428a800000000000000000000019806c0360f680000000000000000001000404040000000000000000000000001e000003c0078018258b163658d8d8dfffffffffffffe19e06703383e619e07cc0f9839cf1e3c3cf0f0f0ffffffffffffffc3fc0fe07f007c3fc00f801f01f
  | 6 => 0xe1c38b8e2e2e2e000000000000001f807c03e0f781f81ef03de0de1c3871718181818000000000000003f00f807c1ef03c001c00380383060c0c30303030000000000000007801c00e001c0780038007007050a14545151515000000000000000cc03601b07b40cc0f681ed06d
  | 7 => 0x1c3870f0c0c0c0c000000000000007e01f00f80ff01e000e001c01c3468d1d3474747400000000000000f303d81ec1fd0f303fa07f41f4408103040c0c0c0000000000000018006003003e018007c00f8038081020600000000000000000000003000c006007c00000000000000
  | 8 => 0x1e3c78f80000000000000000000007f81fc0fe0ff800000000000003c780003c7c000000000000000000ff03f80000000ff03fe00000007801e007800f80000000000000001fe00003f80001fe00000ff8000e1c3878e1e1e1e000000000000003f00f807c07f83f00ff01fe07e
  | 9 => 0xa3fc8ffa3fe43fffffffffffffff981fffc107fff981ffff0403fff448d9b94486e6e7fffffffffffff303041e38f3f130304038fc73c68912243cdcdcdcfffffffffffffe6060830418403f878fc71f8e78cf1e3c7cf1f1f1ffffffffffffffc3fc0fe07f07fc3fc0ff81ff07f
  | 10 => 0xaedffffaecffffffffffffffffff99f9e7fffffff99f9e0ffffffff5dbb7675d9d9d9ffffffffffffff33f3cf9e7ce0f33f3c1e783ce3c2850a2a2828a8a8000000000000006601b00d83da06600340f6836d93264e59393939fffffffffffffcf0c1c60e30fc4f0c1f883f10f1
  | 11 => 0xf166c5cf1735173ffffffffffffffe0638f1c19f8fe063f1c4219e3e2c58a8e6e6e6e7ffffffffffffffc0c706383210fc3c7e38fc73c6fbf7edefb7b7b7fffffffffffffe7fe7ff3ff9c3e7fe787cf0f9cfdf7efdfdf7f7f7ffffffffffffffcffcffe7ff3ffcffcfff9fff3ff
  | 12 => 0xffffff7ffdfdfdfffffffffffffffffffffffff0fffffe1ffc3ff3fe6cd9a9e6a6a6a7ffffffffffffffc3c71e38f211fc3c4238847247cd9b373cdcdcdcfffffffffffffff878e3c71e7e3f878fc71f8e78f8ff63ff8ffa8fffffffffffffffff03fff8e0fffff03fffe210fff
  | 13 => 0x512244c00000000000000000000066061830c18f8000000000000000408111044444440000000000000003001800c1e100303c20784184081022200000000000000000000000600300183c200000000000000000004001010100000000000000000000000007800000f001e0060
  | 14 => 0x63468d8e14141400000000000000781e20f1079f0f806200c401900c2850a0c28282800000000000000f00c406203200f00c40188032014c993334cccccc80000000000001987863c31e3e398787c70f8e38a89122628989898000000000000033030c1860c7c33030f861f0c70
  | 15 => 0x7202c807201720000000000000007e180031c60007e18000c7e2000e2c58b8e2e2e2e00000000000000fc0c7063833f0fc0c7e18fc33c1c58b171850505000000000000001f818e0c7067e1e01880310064031a346c71b1b1b100000000000003c0f107883cf87c0f1f0e3e1ce1
  | 16 => 0x512244c51311130000000000000066061830c18f866061f0c0218e1e6cd9b9e6e6e6e7ffffffffffffffc3c71e38f3f1fc3c7e38fc73c5cd9b372000000000000000000001f878e3c71e7e2000000000000039b200039b9000000000000000003f0f1c60000003f0f1f88000000
  | 17 => 0xf7efdfdf7f7f7f7ffffffffffffffe7ff9ffcfff9fe7fff3ffe7fe7fffffefffbfbfbffffffffffffffffffffffffe1fffffc3ff87fe7fd7ff5ffd7ff57ffffffffffffffff99fffff27ffff99fffff097fffaf5ebabaeaeaeafffffffffffffff33fc9fe4f84bf33f097e12f92
  | 18 => 0x1fffffefffbfbfbffffffffffffffffffffffffe1fffffc3ff87fe7d6cd9b1b6c6c6c6800000000000019e787bc3de03b9e7807700ee0efbf7efafbebebebfffffffffffffff3ffcffe7f84ff3ff09fe13f93
  | 19 => 0xa142828a0a0a0a0000000000000019806c036006819800d001a01b1027fff1013fffffffffffffffff03000c7ffffff0300019ffffffc204080820202020000000000000006001800c001806000300060060000000000000000000000000000000000000000000000000000000
  | 20 => 0x200000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000576edd9d7676767fffffffffffffccfcf3e79f383ccfcf079e0f38f
  | 21 => 0x8102020808080800000000000000180060030006018000c0018018000001000404040000000000000000000000001e000003c00780180000002000000000000000000000000000000003c000000000000000000000001000000000000000000000000000000000000f00000000
  | 22 => 0x81020a00000000000000000000001800600300f600000000000000100041010001000000000000000003000000601e00300000003000020408082020a020000000000000006001800c001806000300f60060000004000000000000000000000000000000007800000000000000
  | 23 => 0x8003fff8001fffffffffffffffff8000003ffffff8000000ffffffe0000000000000000000000000000000000000000000000000000000204082820a0a0a0000000000000006001800c03d806007b00f6036040810504040404000000000000000c003001807b00c0006000c00c
  | 24 => 0x8102020808080800000000000000180060030006018000c00180180000000000000000000000000000000000000000000000000000000000002000808080000000000000000000000003c000007800f0030050a14145050505000000000000000cc03601b00340cc006800d00d
  | 25 => 0x200000000000000000000000000000000000003c00000000000000040000000000000000000000000000000000000780000204080820202020000000000000006001800c00180600030006006040010004000400000000000000000c000001800000c0000000c000
  | 26 => 0x800202020000000000000000000000000f000001e003c00c0000001000000000000000000000000000000001e000000000000000000002000000000000000000000000000000003c000000000000000000004000000000000000000000000000000007800000000000000
  | 27 => 0xa002800a002a0000000000000000198000036000019800003da0001400000140000000000000000000033000000000003300000000000204082820a0a0a0000000000000006001800c03d806007b00f6036040810504040404000000000000000c003001807b00c0006000c00c
  | 28 => 0xa000080a000000000000000000001980000000f0019800000000001400000140000000000000000000033000000000003300000000000280002028000000000000000000006600000003c00660000000000050810105040404000000000000000cc03001800300cc006000c00c
  | 29 => 0xa1428a800000000000000000000019806c0360f680000000000000142850014545400000000000000003300d806c00003303da07b40002850a0028000000000000000000006601b00d80000660000000000050a00005150000000000000000000cc03600000000cc0f68000000
  | 30 => 0xa1428a800000000000000000000019806c0360f680000000000000142851510101010000000000000003300d806c1ed030001800300302850a2a00000000000000000000006601b00d83da0000000000000050a14540000000000000000000000cc03601b07b40000000000000
  | 31 => 0x20c183020c0c0c000000000000001801e00f007001801e003c007001c387171c5c5c5c000000000000003f00f807c1ef03f03de07bc1bc2850a2a28a8a8a8000000000000006601b00d83da06607b40f6836850a14545000000000000000000000cc03601b07b40cc0000000000
  | 32 => 0xaeddbbbaecececffffffffffffff99f9e7cf3e7f799f9e0f3c1e71e5db80005ddc0000000000000000033f3cf800000033f3fde0000002bb76ecebb3bbb3fffffffffffffe67e79f3cf9c1e67e783cff79c7d76edd9d7676767fffffffffffffccfcf3e79f383ccfcf079e0f38f
  | 33 => 0x800202020000000000000000000000000f000001e003c00c10007fff0003fffffffffffffffff0000007ffffff0000001ffffffc000000000000000000000000000000000000000000000000000000576edddd7777777fffffffffffffccfcf3e79f3fbccfcff79fef3ef
  | 34 => 0x8912220080808000000000000000181c60e306060001c003800601254a95925656567fffffffffffff0c33b19d8cdf10c33be277c4dc4020408002020200000000000000000070038018000007000e0018002448908242424200000000000000030e087043008030e011c02302
  | 35 => 0x8912220080808000000000000000181c60e306060001c00380060010024001001100000000000000000300001c6000003000007030000020408002020200000000000000000070038018000007000e0018000408100040404000000000000000000e007003000000e001c00300
  | 36 => 0xc993230c8c8c8c000000000000001e1c70e3860701e1c0e381c61c193000019180000000000000000003c38e000000003c381c0000000300000030000000000000000000007800000000000780000000000060098006004600000000000000000f000071c00000f00001c0e000
  | 37 => 0x1ebd7af8c8c8c8c000000000000007f9dfcefe6ff81e1c0e381c61c3d7a6463d7d191800000000000000ff3bf9c70c0e0ff3bfe7038c3872e5cbc72f2f2f000000000000001f877c3be1bfc1f877f8eff1bf074e9d5c7575757000000000000000fce3e71f37bc0fcef79def36f
  | 38 => 0x512244451111110000000000000066061830c18086606010c0218215dbb7675d9d9d9ffffffffffffff33f3cf9e7ce0f33f3c1e783ce3ebb76ecebb3b3b3fffffffffffffe67e79f3cf9c1e67e783cf079c7d76edd9d7676767fffffffffffffccfcf3e79f383ccfcf079e0f38f
  | 39 => 0xfdfbf777dddddddfffffffffffffffe7ff3ff9f0f7fe7e1efc3df3dfbf7aeafbbbababfffffffffffffffcffe7f93e12ffcfc3df84be4bd7af5d5d7575757ffffffffffffff99fe4ff27c25f99f84bf097c97af5ebabaeaeaeafffffffffffffff33fc9fe4f84bf33f097e12f92
  | 40 => 0x1000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000000000000007fffffbffefefefffffffffffffffffffffffff87fffff0ffe1ff9f
  | 41 => 0x2000000000000000000000000000000000001e000000000000000004000000000000000000000000000000000003c000000000000000000080000000000000000000000000000000000000f00000000004000000000000000000000000000000007800000000000000
  | 42 => 0x1000404040000000000000000000000001e000003c00780180000002000000000000000000000000000000003c000000000000000000004000000000000000000000000000000007800000000000000
  | 43 => 0x800202020000000000000000000000000f000001e003c00c0000001000000000000000000000000000000001e000000000000000000002000000000000000000000000000000003c000000000000000000004000000000000000000000000000000007800000000000000
  | 44 => 0x8102800a0a0a000000000000000001c00e006f00001de03bc06c0142851514545454000000000000003300d806c1ed03303da07b41b42850a2a00000000000000000000006601b00d83da0000000000000050014005001500000000000000000cc00001b00000cc00001ed000
  | 45 => 0xc993230c8cac8c000000000000001e1c70e3860701e1c0e3bdc61c180261018415840000000000000003c0001c701e003c03c077b81803004c003002b000000000000000007800038e00000780000ef7000064c99186464646000000000000000f0e3871c30380f0e071c0e30e
  | 46 => 0xc9932b0c8c8c8c000000000000001e1c70e386f701e1c0e381c61c193265600000000000000000000003c38e1c70dee000000000000003264c8c32b23230000000000000007871c38e181c07877b8e07187064c00006560000000000000000000f0e3800000000f0ef70000000
  | 47 => 0xa812a00a80aa8000000000000000199c00e366000199c003bda60001020400101010000000000000000003801c00c0000038007000c00020408002020200000000000000000070038018000007000e00180064c99586565656000000000000000f0e3871c37b80f0ef71dee36e
  | 48 => 0xc980000c8c0000000000000000001e1c7000000001e1c0e0000000180260018011800000000000000003c0001c7000003c00007038000020408002020200000000000000000070038018000007000e00180054a95540404040000000000000000cce3671b37b4000e001c00300
  | 49 => 0x810280080808000000000000000001c00e006f00001c00380060001020500101010000000000000000003801c00de000038007000c003a74e8e3a3a3a38000000000000007e71f38f981e07e703ce07987864c99186464646000000000000000f0e3871c30380f0e071c0e30e
  | 50 => 0xc9932b0c8c8c8c000000000000001e1c70e386f701e1c0e381c61c193265619191918000000000000003c38e1c70dee03c381c7038c383004c003002b000000000000000007800038e00000780000ef700000408140050505000000000000000000e007003780000ef01de0360
  | 51 => 0xe153000e2a8c00000000000000001f806ce3800001f81ed381c0001c027001c015c00000000000000003f0001c7c00003f000077bc0003804e0030023000000000000000007e00038f80000780000e07000064c99586565656000000000000000f0e3871c37b80f0ef71dee36e
  | 52 => 0xe993230e8c8c8c000000000000001f9c70e3860701f9c0e381c61c1d327461d195d18000000000000003f38e1c7cc0e03f381c77bcc383a64c8c3a323230000000000000007e71c38e181c07e7038e07187070a9c546004600000000000000000fc03671f07b40f00001c0e000
  | 53 => 0xe9d3a30e8c8c8c000000000000001f9c7ce3e60701f9c0e381c61c1d3a6461d5d1918000000000000003f38f9c70c0e03f3bde7038c383a70a2a32300000000000000000007e71f00d83da0787038000000074e00007570000000000000000000fce3e00000000fcef78000000
  | 54 => 0xe9d3ab8c8c8c8c000000000000001f9c7ce3e6f781e1c0e381c61c1d3a75701010100000000000000003f38f9c7cdef00038007000c003a74eae02020200000000000000007e71f38f9bde0007000e00180074e9d5c6464646000000000000000fce3e71f37bc0f0e071c0e30e
  | 55 => 0xc1fe07fc1ff01fffffffffffffffe007fff001fffe007fffc001ffe8204080820202000000000000000c00c006003000c00c0018003002bb76eeebb3b3b3fffffffffffffe67e79f3cf9fde67e783cf079c7874e9d5c7575757000000000000000fce3e71f37bc0fcef79def36f
  | 56 => 0x4102040412101000000000000000600600300180060061e0c0018008200010820000000000000000000c00c0000001e0c00c00000000010408101040404000000000000001801800c0060018018003000600289122228888888000000000000033030c1860c0433030086010c10
  | 57 => 0x400200040010000000000000000060000030000006000000c0000008204090824242400000000000000c00c0060031e0c00c3c187831810408121040404000000000000001801800c0063c1801800300060020810240000000000000000000003003001800c7800000000000000
  | 58 => 0x410204841010100000000000000060060030018f06006000c0018008204080820202000000000000000c00c006003000c00c00180030010408101040404000000000000001801800c006001801800300060020810202080808000000000000003003001800c0030030006000c00
  | 59 => 0x500000850000000000000000000066000000000f066000000000000a004800a00260000000000000000cc00006180000cc0000187c000140000014000000000000000000019800000000001980000000000020810242090909000000000000003003001800c7830030f061e0c60
  | 60 => 0x5120000513000000000000000000660618000000066061f00000000a204080a20202000000000000000cc0c006003000cc0c0018003001400002140000000000000000000198000000003c198000000000002800000280000000000000000000330000000000033000000000000
  | 61 => 0x512244c00000000000000000000066061830c18f800000000000000a244898000000000000000000000cc0c3061831f000000000000001448900144c4c0000000000000001981860c30000198187c30f8000289120028000000000000000000033030c186000033000000000000
  | 62 => 0x512244c50000000000000000000066061830c18f866000000000000a244898820202000000000000000cc0c3061831f0c00c00180030014489130000000000000000000001981860c3063e00000000000000289122600000000000000000000033030c1860c7c00000000000000
  | 63 => 0xf5ebd7575d5f5d5ffffffffffffffe67f93fc9f097e67e12ffe5f25ebd7aeaebabababffffffffffffffccff27f93e12fccfc25f84be49c58b171c5c5c5c00000000000001f818e0c7067e1f818fc31f8678289122628989898000000000000033030c1860c7c33030f861f0c70
  | 64 => 0x49122424909090800000000000006186063031806618600cc019819ebd7afaebebebebffffffffffffffccff27f93ff2fccffe5ffcbfcbd7af5f5d7575757ffffffffffffff99fe4ff27fe5f99f84bf097c93af40003afa000000000000000003f33fc80000003f33ff90000000
  | 65 => 0x4b162cac10101000000000000000619e06f0378f6e006000c001800962c080965602000000000000000c33c0de003000c33c3db800300164c99382020202000000000000019e1878c3c63f806000300060062c093012c049c04000000000000033c003187800333c000661fc00c
  | 66 => 0x512244c00000000000000000000066061830c18f800000000000000a004800a00260000000000000000cc00006180000cc0000187c00012c58b2b04040400000000000000186781bc0de3db8018003000600248912124848484000000000000030c3031818c0330c3006600cc0c
  | 67 => 0x5a1428ad00000000000000000000679806c0360f6e6000000000000b404d00b40274000000000000000cf300061ec000cf3000187f400164c99382020202000000000000019e1878c3c63f80600030006006289122628989898000000000000033030c1860c7c33030f861f0c70
  | 68 => 0x5b3428adb3a2a2a0000000000000679e1ec0360f6e79e1fd03da0dab644d98b66276600000000000000cf3c3061ef1f0cf3c3e187f71c16c891302800000000000000000019e7860c3063e006600000000002d0b2002d159800000000000000033cc03786000033cc0f6e1f0000
  | 69 => 0x499326a4181818000000000000006187c63e31ef66007c00f801e0093264d4111111100000000000000c30f8c7c63dec03038187030c31060c180020202000000000000001801f00f8078000007000e001802d9b3676d9d9d9d000000000000033cf0f787bc7f73cf0fee1fdc7d
  | 70 => 0x4d9b36b4d8d8d8c000000000000061e7c73e39ef761e7c0ef81de1c9b366c69b1b1b180000000000000c3cf8e7c73c0ec3cf81df03bc393668101363404000000000000001879f1cc006001879f03b00060024c993524d4d4d4000000000000030c3e31f18f7b30c3ef67decf6c
  | 71 => 0x5c037005c01bc00000000000000067e0003ef800067e0000fbfc000a3468d8010101000000000000000cc0fb07d83df000038007000c01468408146c202000000000000001981f603801801981f7c0e0018026cd9b5a6d6d6d6000000000000030f3e39f1cf7bb0f3ef77deef6e
  | 72 => 0x5d2374c0c008c00000000000000067e6183ef98f801e0000381c000b936e46b91b79180000000000000cfc38e7df0c0ecfc381df7f8c3972690017234c00000000000000019f871cc3000019f8703b0f80002e4c991ae464646000000000000033f0e3871c303b3f0e071c0e30e
  | 73 => 0x5dba44c0c8c0000000000000000067e7df30c18f801e1c0e0000000bb72646bb7919180000000000000cfcfbe1c70c0ecfcfbfc7038c3976e000176f0000000000000000019f9f7c00000019f9f7f80000002edc00006460000000000000000033f3ef800000000f0e070000000
  | 74 => 0x40030004001800000000000000006000003e000006000000f800001fbf7efefbbbbbbbfffffffffffffffcffe7ff3ffeffcfc3df87be7976eddbd76f6f6f000000000000019f9f7cfbe7bfd9f9f7fbeff7bf2eddbb786464646000000000000033f3ef9f7cf7f80f0e071c0e30e
  | 75 => 0x5c037005c01bc00000000000000067e0003ef800067e0000fbfc0009f3e7d79b1b1b180000000000000c3ff8ffc7fdefc3cf81df03bc393e781013ebc0400000000000000187ff1fc00600187ff7bf00060020c18300040404000000000000003003e01f00f000000e001c00300
  | 76 => 0x5e002805e002a00000000000000067f800003600067f800003da000bb76edebb7b7b780000000000000cfcfbe7df3dfecfcfbfdf7fbdf976eddbc3232323000000000000019f9f7cfbe7bfc0787038e071872edc0002ede0000000000000000033f3ef800000033f3eff0000000
  | 77 => 0x5f237cc5f31bf30000000000000067fe183eff8f867fe1f0fbff8e0bd36f46bd1b7d180000000000000cff38e7dfcc0ecff381df7fcc39780de017006f00000000000000019fe000fbf80019f80003eff0002f012002f009800000000000000033fc00186000033fc00061f0000
  | 78 => 0x5fbf7efddbdbdbc000000000000067ffdffeffeffe7e7dfefbfdefcbf7efdf1d5d5d5c0000000000000cfffbffdffdff03f3bde77bcdbd7ef0a2b7ef8a8a800000000000019fff7f00d83db9fff7fc0f6836afde00007570000000000000000033ffefe00000000fcef78000000
  | 79 => 0x61c387061c1c1c000000000000007807e03f01f007807e00fc01f00c380000c38000000000000000000f00fc00000000f00fc0000000018000001800000000000000000001e000000000001e0000000000003001c003000e00000000000000003c00001f800003c000007e00000
  | 80 => 0x71e3c7c71f1f1f000000000000007e07f83fc1ff87e07ff0ffe1fe0c78f1f1c7c7c7c40000000000000f03fc1fe0ffe1f03ffc3ff87f87bf7efcfbf3f3f3ffffffffffffffe7ff9ffcffc1fe7ff83ff07fc7f76fdd9f767e767ffffffffffffffcfcf3ff9f383fcfcf07fe0f38f
  | 81 => 0xf5ebd7575d5d5d5ffffffffffffffe67f93fc9f097e67e12fc25f25ebd7aeaebabababffffffffffffffccff27f93e12fccfc25f84be49cf9f3f3870707000000000000001f87fe3ff1ffe3e01f803f007c039e1e7839e0f9e000000000000003f0ff01fe3f803f0ff007ff1f80
  | 82 => 0x69d3a7269c9c9c800000000000007987e63f31f067987e0cfc19f18d3a0404d39010100000000000000f30fcc006000cf30fc180030031870e1c1870707000000000000001e01f80fc07c01e01f803f007c07fffffbffefefefffffffffffffffffffffffff87fffff0ffe1ff9f
  | 83 => 0x61c000061e0000000000000000007807e000000007807fe00000000c3870e0c383c3800000000000000f00fc07e03e00f00fc01ff83e01800e021808780800000000000001e00000fc003c1e000783ff00303001c003000f00000000000000003c00001f800003c000007fe0000
  | 84 => 0x61c387861e1e1e000000000000007807e03f01ff07807fe0ffc1fc0c3870f0c38383800000000000000f00fc07e03fe0f00fc01f803e01870e1e0000000000000000000001e01f80fc07fc0000000000000030e1c3830f0e0e000000000000003c03f01f80f803c03ff07e00f80
  | 85 => 0x6a178006a2bc0000000000000000799806ff0000079981edfc00000d407500d403d4000000000000000f330007e6c000f330001ffb4001a74e9e9a7a7a7a00000000000001e61f98fcc7fd9e61ffb3ff67f634e9d3d34e4e4e400000000000003cc3f31f98ffb3cc3f067e0cf8c
  | 86 => 0x6bd400061c000000000000000000799fe6c0000007807e000000000d7875e0d783d7800000000000000f33fc07e6fe00f33fc01ffb7e01af0e1c1af0707000000000000001e67f80fc07c01e67f803f007c0350bd457000e00000000000000003ccc037f9b07b7c000007e00000
  | 87 => 0x6bd7afae1c1c1c00000000000000799fe6ff37ff6f807e00fc01f00d7af0e0d7d783800000000000000f33fcdfe03e00f33ffdbf803e01af50a2b870000000000000000001e67f9b00d83dbe01f80000000035ea00035f5000000000000000003ccff360000003ccfff68000000
  | 88 => 0x61c000061c0000000000000000007807e000000007807e000000000c380000c38000000000000000000f00fc00000000f00fc000000003bf7efefbf3f3f3ffffffffffffffe7ff9ffcfffdfe7ff83ff07fc7b5ebd7d75f5f5f500000000000003ccff37f9bffb7ccfff6ffedfed
  | 89 => 0x6dc3b706dc1cdc0000000000000079e7e03f39f0079e7e00fc1df00d937000d91b80000000000000000f3c38e7e00000f3c381df800001b00ec01b00730000000000000001e78000fce0001e780003f0700030e1c3830e0e0e000000000000003c03f01f80f803c03f007e00f80
  | 90 => 0x6ddbb736dcdcdcc000000000000079e7e73f39f0779e7e0efc1df1cdbb70e0db9b83800000000000000f3cfce7e03e00f3cfc1df803e01b764c8db73232300000000000001e79f9c38e181de79f838e0718736ec00036e6000000000000000003cf3f380000003cf3f070000000
  | 91 => 0x60038006001e00000000000000007800003f000007800000ffc0001fbf7eeefbbbbbbbfffffffffffffffcffe7ff3e1effcfc3df87be79c78f1d1c74747400000000000001f81fe0ff07c21f81f843f087c877efdf9f7e7e7e7ffffffffffffffcfff3ff9ff83fcfff07fe0ff8f
  | 92 => 0x61c387861e1e1e000000000000007807e03f01ff07807fe0ffc1fc0c3870f0c38383800000000000000f00fc07e03fe0f00fc01f803e01870e1e1870707000000000000001e01f80fc07fc1e01f803f007c030e000030f0000000000000000003c03f000000003c03ff00000000
  | 93 => 0x6bd7afaebebebea0000000000000799fe6ff37ff6f99ffedffdbfdad7af5f5c38383800000000000000f33fcdfe6ffedf00fc01f803e01af50001afa800000000000000001e67f9b0000001e67ffb40000003501d403500f50000000000000003ccc001f9b0003ccc0007fed000
  | 94 => 0x6e9bba36e8dee8c000000000000079f9c73f3e60779f9c0effde61cdc2f715d80398000000000000000f3f00dfe7c1edf3c0001f838001b80ee01b807b8000000000000001e7e000fcf8001e7e0003ff780036eddbdb6f6f6f600000000000003cf3f39f9cffbbcf3ff77feefee
  | 95 => 0x6fdc0006fee0000000000000000079ffe7c00000079fffef0000000dfaf7f5db839b800000000000000f3ffcdfe7ffedf3cfc01f83be01bf0efc1bf07bf000000000000001e7ff80fcffc01e7ff803ff7fc0374fdd5f646e64600000000000003cfce3ff9f37bfcf0e077e0e30e
  | 96 => 0x6fdfbfbedcdcdcc000000000000079ffe7ff3fff7f9e7e0efc1df1cdfbf6e6dfdf9b980000000000000f3ffcffe73e0ef3fffdff83be39bf7e1c1bfbf07000000000000001e7ff9ffc07c01e7fffbff007c037ee991b7f7464600000000000003cfff3e71c303bcffff79c0e30e
  | 97 => 0x71c240071c1300000000000000007e07e030c00007e07e00c3e0000e247898c00380000000000000000fc0c307f831f0f000001f800001c00f001c007c0000000000000001f80000ff00001f800003ff800037efdfdf7f7f7f700000000000003cfff3ff9fffbfcffff7ffeffef
  | 98 => 0x71e000061c0000000000000000007e07f800000007807e000000000e3870e0e38383800000000000000fc0fc07e03e00fc0fc01f803e01c70f1c1c707c7000000000000001f81f80ff07c01f81f803ff87c038e1c3838e0e0e000000000000003f03f01f80f803f03f007e00f80
  | 99 => 0x71e3c7071c1c1c000000000000007e07f83fc1f007e07e00fc01f00e3c70e0e3e383800000000000000fc0ff07e03e00fc0ffe1f803e01c789131870000000000000000001f81fe0c3063e1e01f80000000038f000038f8000000000000000003f03fc00000003f03ff80000000
  | 100 => 0x71e3c7c61c1c1c000000000000007e07f83fc1ff87807e00fc01f00e3c78f8c38383800000000000000fc0ff07f83ff0f00fc01f803e01c78f1f0020202000000000000001f81fe0ff07fe00007000e0018038f1e3e0040404000000000000003f03fc1fe0ffc0000e001c00300
  | 101 => 0x79f3e7e69c9c9c800000000000007f87fe3ff1ffe7987e0cfc19f18f027c04f013f0100000000000000ff000c7fe000cff00019fff0033d7af5f5d7575757ffffffffffffff99fe4ff27fe5f99f84bf097c938f1e3e38f8f8f800000000000003f03fc1fe0ffc3f03ff87ff0ff0
  | 102 => 0x7bf40006bea000000000000000007f9ffec000000799ffed0000000f787de0f783f7800000000000000ff3fc07fefe00ff3fc01fff7e01ec80001ecc000000000000000001fe78600000001fe787c00000003d0a0003d15000000000000000003fcc0360000003fcc0f68000000
  | 103 => 0x7bf7efeebebebea00000000000007f9ffefff7ffef99ffedffdbfdaf7ec898f7f662600000000000000ff3ffde1831f0ff3fffb87c31c1efd0a2befe8a8a80000000000001fe7ffb00d83dbfe7fff40f6836bdfa00038f8000000000000000003fcfff60000003f03ff80000000
  | 104 => 0x7dc3f707dc1fdc000000000000007fe7e03ff9f007fe7e00fffdf00f937e46f91bf9180000000000000ffc38e7ff0c0effc381dfff8c39f00fc01f007f0000000000000001ff8000ffe0001ff80003fff0003dfbf7f78f8f8f800000000000003fcfff7ffbfff7f03ff87ff0ff0
  | 105 => 0x7dfa44c6dcc000000000000000007fe7ff30c18f879e7e0e0000000fbf2646fbf919180000000000000ffcffe1c70c0effcfffc7038c39f7e0001f7f000000000000000001ff9ffc0000001ff9fff80000003ef1fbe36e0e6e000000000000003ff3fc1ffcffc3cf3f007e0ef80
  | 106 => 0x7dfbf7f7dfdfdfc00000000000007fe7ff3ff9fff7fe7ffefffdffcfbf7efedb9b9b980000000000000ffcffe7ff3ffef3cfc1df83be39f7eedcdf7f737300000000000001ff9ffcfce7c1dff9fffbf077c73efdbb7b6e6464600000000000003ff3ff9f7cf7fbcf3f071c0e30e
  | 107 => 0xffebd757fd5d5d5ffffffffffffffffff93fc9f097fffe12fc25f25fdbb767fd9d9d9fffffffffffffffff3cf9e7ce0ffff3c1e783ce3df80fe01f807f8000000000000001ffe000fff8001ffe0003fff8003f000003f00000000000000000003ffc0000000003ffc0000000000
  | 108 => 0x7e000087e20202000000000000007ff80000000f07ff81e003c00c0fc07f00fc03fc000000000000000fff0007ffc000fff0001fffc001f840809f82020200000000000001ffe01800c0019ffe00300060063f01fc03f00ff0000000000000003ffc001fff0003ffc0007fff000
  | 109 => 0x7e1428afe2a2a2a00000000000007ff806c0360f6fff81ed03da0dafc28515fc0000000000000000000fff00d806c1edfff00000000001f84fe09f827f8200000000000001ffe018fff8019ffe0033fff8063f000003f00000000000000000003ffc0000000003ffc0000000000
  | 110 => 0x7e9d3abfe8c8c8c00000000000007ff9c7ce3e6f7fff9c0e381c61cfd32646fd1919180000000000000fff38e1c70c0efff381c7038c39fa04081fa0202000000000000001ffe7003801801ffe7000e001803f000003f00000000000000000003ffc0000000003ffc0000000000
  | 111 => 0x7f2244c7f31313000000000000007ffe1830c18f87ffe1f0c3e18e0fe44898fc0000000000000000000fffc3061831f0fff00000000001fc0ff01fc07fc000000000000001fff800fffe001fff8003fffe003f810203f80808000000000000003fff001800c003fff0006000c00
  | 112 => 0x7fdbb737fcdcdcc00000000000007fffe73f39f077fffe0efc1df1cffaf5f5ff8383800000000000000ffffcdfe6ffedffffc01f803e01ff0e1c1ff0707000000000000001ffff80fc07c01ffff803f007c03fddbb7bf46464600000000000003fffef9f7cf7fbffce071c0e30e
  | 113 => 0x7ffe0407fff010000000000000007ffffff0018007ffffffc001800fff8404fffc10100000000000000ffffff806000cffffffe0030031fff0001fff800000000000000001ffffff0000001ffffffc0000003ff1e3e3fe0e0e000000000000003ffffc1fe0ffc3ffff007e00f80
  | 114 => 0x7ffffff8000000000000000000007ffffffffffff80000000000000fffff00fffffc000000000000000fffffffffc000ffffffffffc001ffffe01f80000000000000000001fffffffff8001ffe00000000003ffffc00000000000000000000003fffffffff00000000000000000
  | 115 => 0x7ffffff8c8c8c8c00000000000007ffffffffffff81e1c0e381c61cfffffff010101000000000000000fffffffffffff00038007000c01ffffffe323232300000000000001ffffffffffffe0787038e071873ffffffc404040400000000000003ffffffffffffc0c0006000c00c
  | 116 => 0x7ffffffe1c1c1c000000000000007fffffffffffff807e00fc01f00fffffffc38383800000000000000ffffffffffffff00fc01f803e01fffffff040404000000000000001fffffffffffff80180030006003ffffffc746464600000000000003ffffffffffffc0fce071c0e30e
  | 117 => 0xffffffffc0000000000000000000ffffffffffffffff00000000001fffffffc70707000000000000001ffffffffffffff81f803f007c03fffffff6e6e6e600000000000003fffffffffffffcf3f077e0ef8e
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xf5ebc00f3cf00026ed376bf6800276d4edabda000000000000000014a950014514000451a28d3c100046828d053040000000000000000070e1800618600006d036836c00004d809b01b0000000000000000001fff0003ffc000001bfffbfc0000006f7ffff
  | 1 => 0xe1861800000000000006a80b6016c06c00000000000000003ffffc03ffff000dffeffffff000deffbdffffc00000000000000007f01f807e07e001bff0007efe001bdfc0007ff80000000000000000cf9f300cf3cc0034dba6de7d80034bb6976e76
  | 2 => 0x20408002000002080840420c0020818003000000000000000000000408100040000041010808418004103000600000000000000000000000fff8001ffe000000dfffdfe00000037bffff80000000000000000001c3000030c00000006d02d80000000136036
  | 3 => 0x2a40a802a00a020a28c0429e0820a3c10300982000000000000000043810c04300304103680841b6041036c06000d80000000000000000810200080000082021010830008206000c00000000000000000000102040000000010404202106000000800100000
  | 4 => 0x5fc17e05f83f8426ffc089fbf8426f7f0025ffe000000000000000083820c0830430840368110136084026c00480d8000000000000000102040838618610804402200241aa02d805b01b0000000000000000102040010000010404202106001040c00180000
  | 5 => 0xa1428400000002880a40520d200001000200000000000000000000142850814208205101480a41a405103480690090000000000000000183060818208218a065032832418a06480c90090000000000000000204081020410421008804400482100090012012
  | 6 => 0xe1c3860e186186a81b40da0db06a81b6036c06c0000000000000001c3870c1830c30d503681b41b6094026c04d80d80000000000000003060c1830618612804c026006c12800d801b01b000000000000000050a142050820814405202906901440d201a4024
  | 7 => 0xe1c3860c186186a81b40da0db04a0136026c06c0000000000000001c3870c1c30c30d503681b41b60d5036c06d80d80000000000000003870e183861861aa06d036836c1aa06d80db01b000000000000000070e1c300000003540da06d06d80000800100000
  | 8 => 0xe1c38600000006a81b40da0db000010002000000000000000000001c380001c30000d503680001000d5036c02000000000000000000003800e003801801aa00003681001aa02000db000000000000000000070e1c3070c30c3540da06d06d83540db01b6036
  | 9 => 0x11fc47e11f89f8816ffc105fbf8816f7f0403ffe0000000000000002042950204514102041228d2c110204028d0530400000000000000040810224a8a282040820410402a868b05160a60800000000000000070e1c3070c30c3540da06d06d83540db01b6036
  | 10 => 0x7063ffe7067ff995164bffff7f9951609feffffe000000000000000e0c1830e0c30c32a2c9164860932a2c1258246240000000000000014187af1418f3c2441924ddadda24418253b6af68000000000000000912244091041050c1460a30e0450c1c08381081
  | 11 => 0xa402800a00a000228c0009a0800234100009820000000000000000000001254514000000000000054345828b05304000000000000001d1a3469d1a69a75c5d62eb0c3675c586cb0d8cd800000000000000393264c3930c30dacb665b31e24dacbc49789189
  | 12 => 0x7060c187061861951648b2430499516092c1231200000000000000020408102041041020410208201102040208042040000000000000000810200080000082021010830008206000c000000000000000000000fe03f00fc0fc0037fe000fdfc0037bf8000fff
  | 13 => 0x82850a0000000220a0850428e000001000200000000000000000001254a951254514543451a28d3c154347828f053040000000000000024a952a0000000a868a3451a78200004000800000000000000000004142850414104110504282147011050e021c0440
  | 14 => 0x92a54a890a28a2a1a28d1469e0a812341468298200000000000000121428512145145024412209241502448289053040000000000000024a952a24a8a28a868a3451a782a868f051e0a608000000000000004142850414104110504282147011050e021c0440
  | 15 => 0x92014809202802a180011460402a180804782000000000000000001254a951254514543451a28d3c154347828f053040000000000000024a952a2428a28a868a3451a782a048d051a0a608000000000000004952a54495145150d1468a34f0550d1e0a3c14c1
  | 16 => 0x1059e167059c39c4269b6489cbb44269769025cec000000000000001254a951254514543451a28d3c154347828f053040000000000000024a952a0000000a868a3451a78200004000800000000000000000004952000495000150d146000040150d1e08080000
  | 17 => 0x1270e1c3270c30d66d996ccb4c9566d992b3254240000000000000024a142864a1861a8cb225912812a8cb025604a84800000000000000497f85fc97f0ff519fffb227eff519fdfec097ff80000000000000092850a19286186a32c89644a04aa32c095812a12
  | 18 => 0xffffffffffffffe0810204081041008002001001200800240048048000000000000002ead5ab6eadb6dbaebeb5f5ae1bbaebc37786ee6c00000000000000555ab56d55b6db34d3d69eb5c3734d386e70ddcd8000000000000009a952a59a96596e3ad8d6c6a84ee3ad09da13a93
  | 19 => 0xffffffffffffffe5870e1c5871c70990668334316899062d0c5a35bffffffffffffffc90a7ffc90afff03008c6fffeff0300859bdfffffffffffffffffff9214285121451406011808c085806010b02160967ffffffffffffff242850a2428a280c023011810b00c0216042c12c
  | 20 => 0xffffffffffffffe8a012808a02402288001052040228808043c8001ffffffffffffffd1122449112492410404202106441040c88191193ffffffffffffffa0204082020820800800400208080081010202207ffffffffffffff3c3870e3c38e38ce8b3459a18b4ce8b16962d1ad
  | 21 => 0xffffffffffffffec8d1a34c8d34d2182461230a36218246c48d8ad9ffffffffffffffd152a549152492451414a0a51e445143c88791193ffffffffffffffa2a54a900000008a2829414a3c800004000800007ffffffffffffff454a000454800114505200004011450f20080000
  | 22 => 0xffffffffffffffecad5ab4000000238a4e5272af600001000200001ffffffffffffffd952b548900280471414a4e51e4030020014b0003ffffffffffffffb2946a53294d148e211849c89588e212b12f60967ffffffffffffff656ad5a20208211c527293957b00802840508108
  | 23 => 0xffffffffffffffed0e3ffed0e7ffa91264b7fff7fa912649defffffffffffffffffffda1c3871a1c71c5224c926496495224c929925727ffffffffffffffb2b56ad32b4d348e293949cabd88e297b12f62b67ffffffffffffff656ad5a2428a291c527293957b00c0296052c12c
  | 24 => 0xffffffffffffffed851e14d853c52990461334216299042c4cda259ffffffffffffffdb1e3c79b1e79e5324cd266966d5324cda99b57b7ffffffffffffffb4b972e34b8e38ac69b34d9af92ac69f253e4ae4fffffffffffffff6870e1c6871c714893249925925489324a6495c9
  | 25 => 0xffffffffffffffedae1eb8dae3ce2b9a649376b64ab9a6c94fdab93ffffffffffffffdb403d01b4078057300026ec08057301009fb4003ffffffffffffffb63c78f363cf3ca6499a4cd2cdaa6499b5336af6fffffffffffffff6c70f1c6c71e714c932499a59254c9324a66d5c9
  | 26 => 0xffffffffffffffedaf5ebcdaf3cf2b9a6ed376bf6ab9a7ed4fdabdbffffffffffffffdb5ebd79a1c71c5734dda6ed7ed5224e929d25727ffffffffffffffb6bd7af0000000ae69bb4ddafda00004000800007ffffffffffffff6d7a95268700015cd37682947914893a48100000
  | 27 => 0xffffffffffffffeda01e80da03c02b980013760402b980804fda001ffffffffffffffdb400001b40000573000000000057301000200003ffffffffffffffb6bd7af36bcf3cae69bb4ddafdaae69fb53f6af6fffffffffffffff6d7af5e6c79e795cd3769bb5fb54c93b6a76d5ed
  | 28 => 0xffffffffffffffedaf5ebcdae38e2b9a6ed376bf6ab9a7c94f92b93ffffffffffffffdb5c3871b5c71c5734c926496495734d929b25727ffffffffffffffb6a54a93680000ae6829414a3c8ae606000c00007ffffffffffffff6d2850a6d28a295cc23011810b15cc25604ac12c
  | 29 => 0xffffffffffffffedaf5ebc0000002b9a6ed376bf680001000200001ffffffffffffffdb5ebd01b5e7805734dda6ec1805734fda9fb4003ffffffffffffffb6bd7a03680000ae69bb4dd8300ae606000c00007ffffffffffffff6d7a0006d780015cd37600004015cd3f68080000
  | 30 => 0xffffffffffffffedaf5ebcdae38e2b9a6ed376bf6ab9a7c94f92b93ffffffffffffffdb5ebd79b1e79e5734dda6ed7ed5324eda9db57b7ffffffffffffffb6bd7af363cf3cae69bb4ddafdaa649db53b6af6fffffffffffffff6d7af5e6871c715cd3769bb5fb54893a4a7495c9
  | 31 => 0xffffffffffffffef0e1c38f0e38e3953649b24b24b9536496c92b93ffffffffffffffdbdfbf7dbdf7df5f74ffa7fd7ff5f74ffe9ffd7ffffffffffffffffb6bd7af36bcf3cae69bb4ddafdaae69fb53f6af6fffffffffffffff6d7af5e6d000015cd3769bb5fb55cc0c00180000
  | 32 => 0xffffffffffffffefaf5ebc7061863bdb6edb76bf699517092e12313ffffffffffffffdf5e8001f5e00077b6dd900010077b6fda4200003ffffffffffffffbe987a63e98f18ef65926dd8d12ef65a25bf68c4fffffffffffffff7870e1c7871c71ca9b24d925925ca9b24b6495c9
  | 33 => 0xfffffffffffffff0f1e3c70f1c71c6ac9b64db4db46ac9b6936d46dffffffffffffffe1a37ffe1a3fff8949266fffeff894906dbdfffffffffffffffffffc3468d1c3471c712924c926506d12920da41b51b7ffffffffffffff7d7af5e7d79e79dedb76dbb5fb5dedbf6b7ed5ed
  | 34 => 0xfffffffffffffff6952a5561451451c5c62e316165145c08b811611ffffffffffffffec68d1a2c68a28a69b98dcc6d88a69bb117622c23ffffffffffffffd850a145851451451710b8858114517022e045847ffffffffffffff968d1a3968e38ea72c9964ca0daa72c1b5836a36
  | 35 => 0xfffffffffffffff6d5ab576d5d75d5e5d72eb961f55e5c3eb87d67dffffffffffffffeda3568eda3ae3abcb265d72836abcb06d70fa8dbffffffffffffffdb56ad5db575d757975cbae587d57970fae1f59f7ffffffffffffffb6ad5abb0a28a2af2eb975cb0fa8a2e045c08b08
  | 36 => 0xfffffffffffffff6d5ab576d5d75d5e5d72eb961f55e5c3eb87d67dffffffffffffffedab0002dab000abcbae1000000abcb87c4000003ffffffffffffffdb468d1db471c757964cb26506d57960dac1b51b7ffffffffffffffb601580b602b02af080175c0002af08005c3e000
  | 37 => 0xfffffffffffffff6f5ebd76d5d75d7eddf6efb6df55e5d3eba7d67dffffffffffffffedebd6aedebaebafdbbedd72d3eafdbb7d72facfbffffffffffffffdbd7af5dbd75d75fb77dbbedb7d5fb76faedf59f7ffffffffffffffb7af5ebb7aebaebf6efb77db6fabf6edf5dbeb3e
  | 38 => 0xfffffffffffffff0d1a3470d1c71c4a493249941b44a4836906d46dffffffffffffffefaf5ebefafbefbbebef5f7ae3fbbebc7f78feeffffffffffffffffdf5e3065f5e61977d7de2c90c1377d78fcb048c4fffffffffffffffb8b162cb8b2cb2caaf25792b826caaf04de09b89
  | 39 => 0xfffffffffffffff6d5ab576d5d75d5e5d72eb961f55e5c3eb87d67dffffffffffffffedab4286dab861abcbae5912812abcb87d604a84bffffffffffffffd952a54d9534d3559754baa5835559706ae0d58d7ffffffffffffff968d1a3968e38ea72c9964ca0daa72c1b5836a36
  | 40 => 0xfffffffffffffff8d9b3678d9e79e4a6933499c3b64a6876d0edcedfffffffffffffff172e5ca020820c51d14e8a79e480092012402803ffffffffffffffe060c186061861801a00d007081801a1034207207ffffffffffffffbebd7afbebefbeefafbd7deb8feefaf1fde3fbbf
  | 41 => 0xfffffffffffffff8f9e3478f9c71e6ae9b649949b66ae9f6916d46dfffffffffffffff1f380031f3000cd5d368000100cd5d3ec0200003ffffffffffffffe3c6cf1e3c79c79ab24cd36d16d9ab22db4fb51b7ffffffffffffffc74b9d28602303355053a6d47922500804936000
  | 42 => 0xfffffffffffffffddfbf7fddffffedb6f7b7bdf3fedb6e7fdcffffffffffffffffffff1f3e7cf1f3cf3cd5d36e9b79f6cd5d3eda7db9dbffffffffffffffe3e7cf9c3471c79aba6dd36f3ed12924da49b51b7ffffffffffffffc7cf9f300000033574dba6de7d80000800100000
  | 43 => 0xfffffffffffffffdffffffdfffffefbefff7fffffefbefffdfffffffffffffffffffffbfffffe1a38e3df7dffeffffff894926d24da8dbfffffffffffffff7fffffb438e39befbffdfffffea449d253a4ae4fffffffffffffffeffffff00000037df7ffbfffffc0000800100000
  | 44 => 0xfffffffffffffffebd7af5ebd75d73cfce7e73ef673cfdecfbd9ed9fffffffffffffffbffffffbfffffdf7dffeffffffdf7dfffbfffffffffffffffffffff7fffffc3471c7befbffdffffff12924da49b51b7ffffffffffffffef8dfe3ef8ff8f7de499bffa2db7de45b6fffa36
  | 45 => 0xfffffffffffffffef5bbd7ef5f75f7edd73efb65f77edcbefbfd67dfffffffffffffffdd2f74bdd2ed2efd614fdf51e4efd63c9f7f9193fffffffffffffffb80ee07b81d81dfa400fbe8101dfa4203eff0007fffffffffffffff6eddbbf6efbefaf3eb9f5cf1fbaf3e3f7c7ef7e
  | 46 => 0xfffffffffffffffefdfbf76d5d75f7efdf7efbeff55e5d3eba7d67dfffffffffffffffdfbf7ec000000efdfbefdf7dfe00002000400003fffffffffffffffbf7ad5fbf75d7dfbf7dbae5a7ddfbf7fae5f59f7fffffffffffffff7ee000f7ec003bf7efa4000403bf7eff1080000
  | 47 => 0xffffffffffffffffb43ed1fb47d47bddc43f776447bddc88ffdb611fffffffffffffffe3c78f3e3cf3cf2afc97e4be49f2afc93f927f27fffffffffffffffc78f1e5851451e55f92fc97c934517022e045847fffffffffffffff7efdfbf7efbefbf7efbf7df7fbbf7eff7dfef7e
  | 48 => 0xffffffffffffffffdf8001fdf8007df7f788000007df7e7f2000001ffffffffffffffff9c7e73f9cfdcfbe6c97f79649fbe6c93f9fd727ffffffffffffffff7efdfff7fffff7dfdefef7cfff7df9fff3ffffffffffffffffffffdfbf7eb0a28a3deff77fbbffb68a2e845d08b08
  | 49 => 0xfffffffffffffffffffffff1e79e7fffffffffffff957f49fe93f93fffffffffffffffffffffedabaebfffffffffffffabcba7d74facfbffffffffffffffff7efdfff7fffff7dfdefef7cfff7df9fff3ffffffffffffffffffffefdfbffefffffefbfbdfdef9ffefbf3ffe7ffff
  | 50 => 0xfffffffffffffffffffffffdffffffffffffffffffdf7f7ffeffffffffffffffffffffffffffedabaebfffffffffffffabcba7d74facfbffffffffffffffff80fe07f81f81ffe400fff8101ffe4203fff8007ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 51 => 0xffffffffffffffffef6b01fef5607ffb6eeeb80807ffb7edb97c001ffffffffffffffffc07f03fc0fc0fff2007ffc080fff2101fffc003ffffffffffffffff80fe05b01581ffe400fff81015784002e9f0007ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 52 => 0xffffffffffffffffffbf7ffffffffffff7bfbdf3fffffefffdfffffffffffffffffffffeb7faffebfebfffbae7ffecbefffb97dfffecfbffffffffffffffffd6ad5ffd75d7fff75cbae587dfff72fae5f59f7ffffffffffffffff7bfdeb602b03ffdb77fff5fb6af08805d3e000
  | 53 => 0xffffffffffffffffffffd7ff5d75ffffffffff6df7ffddbebb7d67dffffffffffffffffffd6affffaebffffffdd72d3efffffff72facfbffffffffffffffffff7af5b56001ffffff6ddafdb57974f88800007fffffffffffffffffe000fffc003fffffe4000403ffffff9080000
  | 54 => 0xfffffffffffffffffffffffdffffffffffffffffffdf7f7ffeffffffffffffffffffffffffffffbffffffffffffffffffbefefffdfffffffffffffffffffffffffffc79e79fffffffffffffe55fd27fa4fe4ffffffffffffffffffffffb6aebafffffffffffffeaf2e9f5d3eb3e
  | 55 => 0xfffffffffffffff81ff07f81fe1fe006fff401fbfe006f7fd081ffffffffffffffffff03060c3030c30c00d006803840c00d081a103903fffffffffffffffffffffdf5f7dffffffffffffff77d7cfef9fddffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 56 => 0xfffffffffffffff8b970618b9618628e8a7401ca0628e9e4d181c81fffffffffffffff172a54b030000c51d14a0a51e4c00d2800400003ffffffffffffffe264c996265965821a08d0470c9821a1934327327ffffffffffffffc2c58b1c2c71c7213489a44e14b2134296852e52
  | 57 => 0xfffffffffffffff8d1b3478d1e71e4a493349941b64a4836d0ed46dfffffffffffffff172e5cb172cb2c51d14e8a79e4c51d3c9a793993ffffffffffffffe2e5cb960618618a3a29d14f3c9801a5034a07207ffffffffffffffc5cb9720000003147453a29e7900000800100000
  | 58 => 0xfffffffffffffff8f9f3e78d9e79e6ae9b74dbcfb64a6976d2edcedfffffffffffffff1b366cf1b3cf3c94d266933876c94d0eda1db9dbffffffffffffffe366c186367861929a4cd007081929a1db4207207ffffffffffffffc6c19b0c6c33c3253401a4ce1032534206876e40
  | 59 => 0xfffffffffffffff8e952a58e000066aa0a50528f266a81800300001fffffffffffffff1c067031c0cc0cd500069b4080cd50101a7d8003ffffffffffffffe38000063800019aa00000000019aa02000400007ffffffffffffffc7cf9f3c7cf3cf3574dba6de7db3574fb69f6e76
  | 60 => 0xfffffffffffffff8f9c0018f980066ae9b400008066ae9f60100001fffffffffffffff1f060c31f0c30cd5d006803840cd5d181a303903ffffffffffffffe3e7cf9e3c71c79aba6dd36f3ed9ab26da4db51b7ffffffffffffffc78d1a3c78e38f35649924ca0db35645b48b6a36
  | 61 => 0xfffffffffffffff8f9f3e70d1c71e6ae9b74dbcfb44a4936926d46dfffffffffffffff1f3e7cc000000cd5d36e9b79f600002000400003ffffffffffffffe3e7ce063e79819aba6dd3683019aba7db4fb0007ffffffffffffffc7cf9c0c7000033574dba6d06033540c00180000
  | 62 => 0xfffffffffffffff8f9f3e78e000066ae9b74dbcfb66a81800300001fffffffffffffff1f3e7cf1b3cf3cd5d36e9b79f6c94d2eda5db9dbffffffffffffffe3e7cf9e3c71c79aba6dd36f3ed9ab26da4db51b7ffffffffffffffc7cf9f3c6cf3cf3574dba6de7db2534bb6976e76
  | 63 => 0xfffffffffffffffaf0b3c3af0e70f6ed913cdb44976ed892f3ed425fffffffffffffff4b162c74b1c71e8cf227913852e8cf0a5e14b94bffffffffffffffe7efdfbe7efbefbafaefd77f7efbafafdf5fbf7bfffffffffffffffc7cf9f3c7cf3cf3574dba6de7db3574fb69f6e76
  | 64 => 0xfffffffffffffffc9d3a75c9d75d6186c63631e366186c6cd8d9ed9fffffffffffffff5f3e7cf5f3cf3eddf36f9b79f6eddf3ede7db9dbffffffffffffffebe7cf9c9430c3dbbe6df36f3ed519644ac895097ffffffffffffffd7ce000d7cc003b77cda4000403b77cfb1080000
  | 65 => 0xfffffffffffffffdbf7efd8186186b9eeef777ff6e006940d281c81fffffffffffffffb7ee0c3b7ec30d73ddde803940d73dfdba303903fffffffffffffff3f7efd92145159ebb7ddbefbfc06014b02960967ffffffffffffffe729dcae72bb2b3d4231b7d12b33d42566dfe12c
  | 66 => 0xfffffffffffffffdfffffed0e38e6fbefff7fffffa9127494e92b93fffffffffffffffbdc7f73bdcfdcdf74c96ffd6c9df74d93bffd727fffffffffffffff7fffffe3679e7befbffdffffff929a5db4bb73b7ffffffffffffffeefdfbfeefffff6db7bdbdef9ff6db73fee7ffff
  | 67 => 0xfffffffffffffffdef5ebd8e00006fba6ed376bf6e6a81800300001fffffffffffffffbc07f03bc0fc0df70006ffc080df70101bffc003fffffffffffffff7fffffb63cf3dbefbffdfffffea649db53b6af6fffffffffffffffeffffffeffffff7df7ffbffffff7df7ffeffffff
  | 68 => 0xfffffffffffffffdffdebddffbcf6fbeffd376bf6efbefff4fdabdbfffffffffffffffbf3ffcfbf3ff3df7d36efff9f6df7d3edbfff9dbfffffffffffffff7e7cf9b680001befa6dd36f3ecae606000c00007ffffffffffffffef7b9c0ef7b3037dd377a6d06037dd3f6e9f6000
  | 69 => 0xfffffffffffffffebd7af5e1c71c73cfce7e73ef67147d48fa91e91fffffffffffffffd7af5ead2aaaae79f9cfce7deca38ba5974b2cb3fffffffffffffff870e1c5851451c51f10f8878914517022e045847ffffffffffffffeffffffeffffff7df7ffbffffff7df7ffeffffff
  | 70 => 0xfffffffffffffffefdfbf7eddf7df7efdf7efbeff75e7d7efafdefdfffffffffffffffdbb76efdbbefbebcfae7d73c7eebcf8fdf1fbdfbfffffffffffffffb76c187b77861d79f5cf007081d79f1fbc207207fffffffffffffff5ebd7af5ebaeb9e7e73f39f7b39e7ef67decf6c
  | 71 => 0xfffffffffffffffee03b81ee076077e9003efa04077e9080fbfc001fffffffffffffffdfbf7eec28a28efdfbefdf7dfea28ba117422c23fffffffffffffffbf7a147bf7451dfbf7db885a11dfbf7fae445847fffffffffffffff7efdfbf7efbefbf7efbf7df7fbbf7eff7dfef7e
  | 72 => 0xfffffffffffffffef9fbe76c056077ef9b7efbcfb55e1100ba7c001fffffffffffffffdeb77afdebeebefdbae7df6cbeefdb97df7facfbfffffffffffffffbd6ce07bd7981dfb75cf368101dfb72fbcfb0007fffffffffffffff7ad5abf7aebafbf6eb975cb0fbbf6e5f5cbeb3e
  | 73 => 0xfffffffffffffffefdf3e76d580077efdf7cdbcfb55e5d3e2200001fffffffffffffffdfbd6afdfbaebefdfbedd72d3eefdfbfd72facfbfffffffffffffffbf70007bf6001dfbf7d2000201dfbf7f88400007fffffffffffffff7ee000b6ac003bf7efa4000402af2e9f1000000
  | 74 => 0xffffffffffffffff0e3c39f0e78e795364bf24b24f953649fc92b93fffffffffffffffdfbf7eedabaebefdfbefdf7dfeabcba7d74facfbfffffffffffffffbf7efdfbf7df7dfbf7dfbefbfddfbf7fbeff7bf7fffffffffffffff7efdfbb6aebafbf7efbf7df7faaf2e9f5d3eb3e
  | 75 => 0xffffffffffffffffe03f81fe07e07ff9003ffe0407ff9080fffe001ffffffffffffffffffffffdbbefbfffffffffffffebcfafdf5fbdfbffffffffffffffffffc187fff861fffffff007281fffffffc607207fffffffffffffff8f1e3cf8f3cf3cabf25f92f927cabf24fe49fc9
  | 76 => 0xffffffffffffffffe01e81fe03c07ff9001b760407ff90806fda001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffff7dfdfffbffffffffffffffffffffffee1cfffdc73fffffed925d27ffffffb6c95c9
  | 77 => 0xfffffffffffffffff9ffe7ff9ff9ffff9b7fffcfb7fff9f6ffffcedffffffffffffffffeb7faffebfebfffbae7ffecbefffb97dfffecfbffffffffffffffff80fe07b81d81ffe400fff8101dfa4203eff0007ffffffffffffffff019c0ff03303ffc801e6d0203ffc84079f6000
  | 78 => 0xffffffffffffffffffffffefdf7dffffffffffffff7efdfefbfdefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7af7ffef3dffffff6ddafdbffffffdbf6af6ffffffffffffffffffe000fffc003fffffe4000403ffffff9080000
  | 79 => 0xffffffffffffffff1e3c79f1e79e7957e4bf25f24f957e49fc93f93fffffffffffffffe3c0003e3c000f2afc91000000f2afc924000003fffffffffffffffc3870e7c38e39e54d926c92c93e54d925b24ae4ffffffffffffffff801e00f803c03ca8801f920003ca88007e49000
  | 80 => 0xffffffffffffffff3e7cf9f3e79e7b5fecff67fe4fb5ffc9ff93f93fffffffffffffffe7cf9f3e7cf3cf6bfd9fecffc9f6bff93ff27f27fffffffffffffffc78f1e7c79e79e55f92fc97c93e55f927f24fe4ffffffffffffffff831e0cf833c33ca8b25f921827ca8b04fe49189
  | 81 => 0xffffffffffffffff5ebd7bf5efbefd77f5bfadf2dfd77e5bfcb7fb7fffffffffffffffea17a87ea1f61faeb227f5a812faeb025f96e84bfffffffffffffffcf9f3e7c79e79ed7fb3fd9ff93e55fd27fa4fe4ffffffffffffffff9f1e7cf9f3cf3daff25fb3fb27daff64ffc9fc9
  | 82 => 0xffffffffffffffff9f3e7df9f7df79d7e6bf35f36f9d7e6dfcdbfdbffffffffffffffff3e142bf3e28af3afcd146042cf3afcda50b04b3fffffffffffffffe7cf9f7e7df7de75f9afcd7cdbe75f9b7f36ff6ffffffffffffffffaf5ebdfaf7df7ebbfadfd6f96febbf2dfe5bfdb
  | 83 => 0xffffffffffffffffbf4001fbf0007bdfeec8000807bdffed2100001ffffffffffffffff7c7df3f7cfbcf7bfc97eefec9f7bfd93ffb7f27fffffffffffffffea5fa97ea5f25ef6c29fdda3c9ef6c793ff6a327fffffffffffffffd01f40fd03e03dec801fbb0203dec8407fed000
  | 84 => 0xffffffffffffffffbf7efdfbf7df7bdfeeff77ff6fbdffedffdbfdbffffffffffffffff7efdfbe3cf3cf7bfddfeeffedf2afe93fd27f27fffffffffffffffefdfbf0000001ef7fbbfddffda00004000800007fffffffffffffffdfbe3cfdfbcf3deff77f92fd27defff6fec9fc9
  | 85 => 0xffffffffffffffffaf7c01faf7807bdb6eff240807bdb7edfd92001ffffffffffffffff407d03f40f80f7b2007eec080f7b2101ffb4003fffffffffffffffefdfbf7efdf7def7fbbfddffdbef7ffb7ff6ff6ffffffffffffffffdfbf7efcfbefbdeff77fbbffb7cebfb6ff6dfed
  | 86 => 0xffffffffffffffffbf4001f1e0007bdfeec8000807957f492000001ffffffffffffffff7c7df3f7cfbcf7bfc97eefec9f7bfd93ffb7f27fffffffffffffffef8f1e7ef9e79ef7f92fc97c93ef7fb27f64fe4ffffffffffffffffd7bf5ef803c03dedb77fbb5fb7ca88807f49000
  | 87 => 0xffffffffffffffffbf7efdf1e79e7bdfeeff77ff6f957f49fe93f93ffffffffffffffff7ef8f3f7ef3cf7bfddfe4bf49f7bffdbfb27f27fffffffffffffffefd7af7c78001ef7fbb6ddafdbe55fd248800007fffffffffffffffdfa000fdf8003deff764000403defff69080000
  | 88 => 0xffffffffffffffffdfa347fdfc71fdf7f7ac9941b7df7e7fb06d46dffffffffffffffffbf0003fbf000fbefef1000000fbefcfe4000003fffffffffffffffefdfbf7c79e79ef7fbbfddffdbe55fd27fa4fe4ffffffffffffffffdfbf7efdfbefbdeff77fbbffb7defff6ffedfed
  | 89 => 0xffffffffffffffffde3f79fde7fe7df7e4bfbdf24fdf7e49fcfff93ffffffffffffffffab7803fabf00fbebae7e48000fbeb87df924003ffffffffffffffff00fc07f01f81f7c400fef0001f7c4003f3f8007fffffffffffffffefdfbffefffffefbfbdfdef9ffefbf3ffe7ffff
  | 90 => 0xffffffffffffffffdfbf7ffdfffffdf7f7bfbdf3ffdf7e7ffcfffffffffffffffffffffbf78f3fbff3cfbefef7e4be49fbefcfff927f27ffffffffffffffff7ead5ff7f5d7f7dfdebae587df7df9fee1f59f7fffffffffffffffefc000fefc003efbfbc4000003efbf3f9000000
  | 91 => 0xffffffffffffffffe03f81fe07e07ff9003ffe0407ff9080fffe001ffffffffffffffffbf7efffbfffffbefef7f7be7ffbefcfff9fffffffffffffffffffff7efdfff7fffff7dfdefef7cfff7df9fff3ffffffffffffffffffffefdfbffefffffefbfbdfdef9ffefbf3ffe7ffff
  | 92 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffbefefffdfffffffffffffffffffffffffffc79e79fffffffffffffe55fd27fa4fe4ffffffffffffffffffe000fffc003fffffe4000403ffffff9080000
  | 93 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffbefefffdfffffffffffffffffffffff0007ffe001ffffff2000201ffffffc8400007ffffffffffffffff8dfe3ff8ff8fffec99fffa2dbffec5b7fffa36
  | 94 => 0xfffffffffffffffff5bfd7ff5ff5fffdd73fff65f7ffdcbeffff67dffffffffffffffffdeff7bf80fc0fff6ddfffd7edfbe2201fdfc003ffffffffffffffff80fe07f81f81ffe400fff8101ffe4203fff8007ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 95 => 0xffffffffffffffffffc001fff8007fffffc8000807ffffff2100001fffffffffffffffffefffbfbcffcffffddfffffedfbefe93fdfff27fffffffffffffffff8ffe7ff9ff9ffff92ffffd93ffffb27ffffe4fffffffffffffffffffffffeaffaffffffffffffffefae9f7f7fb3e
  | 96 => 0xfffffffffffffffffffffffdffffffffffffffffffdf7f7ffeffffffffffffffffffffffffeffffffffffffffff7bf7fffffffffbffffffffffffffffffffffff1e7fffe79fffffffc97e93ffffffff64fe4fffffffffffffffffff5abfffebafffffff75cb4fbffffffdcbeb3e
  | 97 => 0xfffffffffffffffffe3381ffe6607fffe4bcda0407fffec9f3ec001fffffffffffffffff3ffcfe00f00ffff36ffff9f6f2a2201fd24003ffffffffffffffff80fe07f81f81ffe400fff8101ffe4203fff8007ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 98 => 0xffffffffffffffffffc001f1e0007fffffc8000807957f492000001ffffffffffffffffff7effffffffffffef7f7be7fffffdfffbffffffffffffffffffffff8ffe7ff9ff9ffff92ffffd93ffffb27ffffe4ffffffffffffffffff1e3cfff3cf3ffff25f92f927ffff64fec9fc9
  | 99 => 0xfffffffffffffffffffff9ffe79e7ffffffffffe4fffffc9ff93f93fffffffffffffffffff8f3ffff3cfffffffe4bf49ffffffffb27f27ffffffffffffffffffcf9fc78001fffffff36f3ede55fd248800007fffffffffffffffffe000fffc003fffffe4000403ffffff9080000
  | 100 => 0xfffffffffffffffffffffffdffffffffffffffffffdf7f7ffefffffffffffffffffffffffffffe3cf3cffffffffffffff2afe93fd27f27fffffffffffffffffffffff7ffffffffffffffffff7dfdfffbffffffffffffffffffffffffffb6aebafffffffffffffeaf2e9f5d3eb3e
  | 101 => 0xfffffffffffffffffffffff9f7df7fffffffffffff9d7f6dfedbfdbffffffffffffffffca7f2bfcafcafff28c7ffc4acfff2959fffc4b3ffffffffffffffffffffffd7befbffffffffffffff5dfd6ffadfedfffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 102 => 0xffffffffffffffffffc001fbf0007fffffc8000807bdffed2100001fffffffffffffffffc7ff3ffcffcffffc97fffec9ffffd93fffff27ffffffffffffffffe70007fe6001fffe6d2000201fffe7d88400007ffffffffffffffff7a000ff78003ffdb764000403ffdbf69080000
  | 103 => 0xfffffffffffffffffffffffbf7df7fffffffffffffbdffedffdbfdbffffffffffffffffffe7cffffcf3fffffff9b79f6fffffffe7db9dbffffffffffffffffff7af7ffef3dffffff6ddafdbffffffdbf6af6ffffffffffffffffffe000fffc003fffffe4000403ffffff9080000
  | 104 => 0xfffffffffffffffffe3ff9ffe7fe7fffe4bffff64ffffec9fffff93ffffffffffffffffeb7faffebfebfffbae7ffecbefffb97dfffecfbffffffffffffffff80fe07f81f81ffe400fff8101ffe4203fff8007ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 105 => 0xfffffffffffffffffff3e7fdf8007ffffffcdbcfb7df7f7f2200001ffffffffffffffffffd6affffaebffffffdd72d3efffffff72facfbffffffffffffffffff0007ffe001ffffff2000201ffffffc8400007ffffffffffffffffffffffef3ff3fffffffffffffefbfa4ff7ffc9
  | 106 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffbefefffdffffffffffffffffffffffffdfffffffffffffffef7effffffffff7fffffffffffffffffffffffdfbfefebaffffffff7df7fbefbfbfdd3eb3e
  | 107 => 0xfffffffffffffffff0a143ff0c30fffd912c894097ffd892b125425ffffffffffffffffcc1833fcc30cfff2c91648609fff2d125a24627ffffffffffffffff80fe07f81f81ffe400fff8101ffe4203fff8007ffffffffffffffff00000ff00003ffc8004000003ffc8401080000
  | 108 => 0xffffffffffffffffe952a5fe92497ffb0a58528f27ffb1e463c88c9ffffffffffffffffd07f43fd0fd0fff6007ffd0c0fff6181fffd103ffffffffffffffff942857f94515ffe51828c0859ffe52b0a560967ffffffffffffffff09fc2ff0bf0bffc811fff0293ffc8527fff024
  | 109 => 0xffffffffffffffffef5ebdfef3cf7ffb6edb76bf6fffb7ed6fdabdbffffffffffffffffdebd7bfc0000fff6ddb6ed7edfff23004600003ffffffffffffffffbcfef7fbdfbdffed9afffaddbffedbb7fffaf6fffffffffffffffff70e1cff71c73ffdb24d925927ffdb64b6c95c9
  | 110 => 0xffffffffffffffffffffffff5d75ffffffffffffffffddbebb7d67dffffffffffffffffeb56affebaebfffbae5d72c3efffb97d72facfbffffffffffffffffd0a147fd1451fff710b885811fff7222e445847ffffffffffffffff8d1a3ff8e38fffec9964ca0dbffec5b58b6a36
  | 111 => 0xfffffffffffffffff9f3e7ff9e79ffff9b7cdbcfb7fff9f6f3edcedfffffffffffffffff3e7cffc0000ffff36f9b79f6fff23004600003ffffffffffffffffe6ff9ffe7fe7fffe4cffff1edfffe3dbffff3b7ffffffffffffffffc1830ffc30c3fffc01e00e103fffc6078c0e40
  | 112 => 0xffffffffffffffffffbf7ffffffffffff7bfbdf3fffffefffdffffffffffffffffffffffefdfbffcf3cffffddfeeffedfffff93ff27f27fffffffffffffffff8f1e7ff9e79ffff92fc97c93ffffb27f64fe4fffffffffffffffffefdfbffaebaffffefbf7df7fbffeedf5dbeb3e
  | 113 => 0xfffffffffffffffffff367fffe79fffffffc99cbb7fffffff1edcedffffffffffffffffffbc7bfff79effffffb66976dffffffedbb57b7ffffffffffffffffff0007ffe001ffffff2000201ffffffc8400007ffffffffffffffffffffffff3cf3fffffffffffffffffe4ffc9fc9
  | 114 => 0xfffffffffffffffffffffe0000007ffffffffffff80001000200001ffffffffffffffffffff03ffffc0fffffffffc180ffffffffffc003fffffffffffffffffffe07f80001fffffffff8301ffe46008c00007fffffffffffffffffffc00000003fffffffff06000000800100000
  | 115 => 0xfffffffffffffffffffffffdffffffffffffffffffdf7f7ffeffffffffffffffffffffffffffffbffffffffffffffffffbefefffdffffffffffffffffffffffffffdb575d7fffffffffffff57974fae9f59f7fffffffffffffffffffff6c79e7bffffffffffffd4c93b6a76d5ed
  | 116 => 0xfffffffffffffffffffffffdffffffffffffffffffdf7f7ffefffffffffffffffffffffffffffe3cf3cffffffffffffff2afe93fd27f27fffffffffffffffffffffe3679e7fffffffffffff929a5db4bb73b7fffffffffffffffffffffffaebaffffffffffffffffeedf5dbeb3e
  | 117 => 0x1fffffffffffffffffffffffc0000ffffffffffffffff23004600003ffffffffffffffffffffffff9e79ffffffffffffffffff27fe4fe4fffffffffffffffffffffffeffffffffffffffffffefbfbfff7ffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x31e913e9cf5f8d73
  | 3, 0 => 0x9fbd1227d49ebf126754
  | 4, 0 => 0x3953d7e24cf8bc99ebf1267d5e54fdf6913eaf2f8bad642ad797c5d6c0d90bcbe2eb610b35e4cfdf8913eaf16b0fc4999d7ad3f7aa44fabc8de651267d5e5f175b1855af5a7afc499d975b3f93a9cfabc8d8cfdf8dc5
  | 5, 0 => 0xe5f175b498a2f1b8bad9fabd50936d6dfe7efc499e9b8badb23f1b8786e2eb67ebc429e1b8b3f91bf1a47d6e2eb6a6f749979b8bad9fabd58936e5f175ade64135b5b9b9fbf1266a6e2eb692fc5d9f5b8b569fbf1266a6e2eb67eb1499adb8bb2a93f1267d6e2eb6d6fc631f5b8bad9fbdd727d6e2eb69cfc499e1b97c5d6c610a5e6e2eb67efb489f5b8bad9fbe9266d6d6d3e7efc499e1b8bada93f1687d6e2cfdf8d2681f5b97c5d6ba9126d6d6cfd74b8429f5b8badb8aa9265e6d6cfe4aa9499f5b8b4c9fbdd267d6e2eb710fc499edb5b3f7e35924786e5eb718aa49979b8b899e3dd267d6
  | 5, 1 => 0xe5f175aea641f5b97c5d6bb112656e5f175b538a2d1b8bad9fab9266b6e2eb67f28529f5b97cad8cfdf8dc6e2eb67f0b5524db8bad9fbe5a27d6d6cfdf8b8499e1b97c5d6d4d56936e2d31f8933b979b97c5d6bf190656e2e1ab4fc499f5b8b3f7b295207d6e2eb728f8621f5b97c5b7aa9265e6e2e167ea9499f5b8badca3dd887d6e2eb724fc6e195b8bad9fbb1267a6e2cfe6aa9499f5b8badc83f1887d6d6cfe4cfc6a9f5b8bad9faa5266b6eb72a7efc489f5b97c7dee51267d6e2e270cfc499f5b8b3c7e24cee676e2eb67f22549f5b8b4c7e24cbc556e2eb67eca429adb8bad9faa9266a6
  | 5, 2 => 0xd6cfdecb8429f5b8badb23f1b47d6d6cfd70853e955b97ad9fb510a6b6e5f175b6b8a2cdb5b3f7e351266a6e77175afc609f5b5b3f7e3510a786e2d4698fc49979b97c59fb250a6b6e2eb6d6fc639f5b97c6dacfdf8dc6e2eb67ef1499f5b8bb09fbf1767d6e2eb6c8fc6c9f5ba7c5d6bf1827d6e5f175ac842979b9fc5d6bf1827d6e2eb724aa49979b5b3f7bae1267d6e5f175b6094aadb8bad9fab554936e5f2b7994499f5b8bad9fb610a6b6e2eb710f7499f5b5ba59fbe9267d6e2eb6c8fc6e1e5b8bad9ebf1267c6e2eb6befc4999db97c5d6c2112566d6e31ee933e979b8badca3a9b07d6
  | 5, 3 => 0xe5f175b3f5e2adb8badc8bf1887d6e5f175b946e2adb8bad9fbf1a2786e2eb67efc499cdb974fa63f1265e6e2e26b0fc499f5b97c5d6e5206dc6e5cfd70b5429f5badca9ebf1267d6e2eb6bcfc499a9b8bad9fabd26696
  | 6, 0 => 0xe5f175b947024cfafada7cfdf8933e955f8bada9bf1ec932f3f338dad9fbf1267d7e971713857e24cfafc5db4fdf8ee499f5f8badad3f126772f3f2f8badca311467d7e5f1698fc499f4bcfc5d6e49f8933e995f5b3f943f1a8933ebf175b3f953f1267d7e5f175b427e24cbcfc5d6cfdf8ef499f5f978c9fbf19c933ebeb71b3f7e24cfa747e6eb69f3f7e24cfafc5d6cfdf8933b9c9f8b3f7e3b9a0933ebf175b537e24cbc557e5f16ad3f7e234fafc5d6da67efc6c1f5fa9c5d6cfdd8933ebf175b3f7e3d9b8657e5f175b3f8a2d0acfc5d6cfdb0853e959f8badd55adf8893ebeb67efc7b359247d7e5f1763ad9fbf1b8fc5d6cfe16fc6e24df97c5d6cfd988535bf378bada9bf1265e7
  | 6, 1 => 0xe97167f227e240fafcbd6d3df8932f159fa5ad9fbf170933ebf175b929faa9267d7e5f175b9451a4cfafc5d6e26befc499f5f8bad943f17c933ebf2e7f257e339267d7e2eb67efc63a4cfafadce57e7efc499f5f97c5d6cfd64930ebf175b4b9fbf1b07d7e97175b887e24cfafc5d6cfdf8ea6c1f5f97ad9faf170853ebf378badca3f1887d7e5f175b947924cfafc5d6cfe76a9499f5fa5c5d6d41f8933ebf2e7f347e351267d7d6e6f253f7e24cfafad9fbf1ac923e9ddf8badca4fdca933ebeb69f3f7e3d9267d7e5eb67efc5c214fafcbe2eb67f0c498d9f5b5d9fbf1e6933ebf2f8bad9fb310a7d7d6e32bf3f7e24cfafc5c955a7efc499f5f97c5d6d91d8933ebf2f8badd5ba9127d7
  | 6, 2 => 0xe2eb692fc499f4aafc5d6cfdf8933e9a1f8badb257df8933ebf175b3f7b3c1267d7e5f16ad3f94a14fafc5d6cfdf8d8621f5f8bad9fbf1b09335bf175b927e371265e7e2eb7293f6c214fafcbd6d3e7f1449959fa3c7d6cfdf8933ebf175b609fbf1266a7d6d3e7efc499f4eefcbe2eb71cfc621f5c01c5d6d91f8d83eb72f5b257e2f9267d7e5f175b3f8e214fafc5d6cfe50fc6b1f5f8bad964a1f8933ebf177d3f7e24cfa6f7e5f175b3f64214fae00e5f175afc451f5b8bad9fc89f8d83ebf2f8bada5c31267d7eaf175b887e24cfafadafcfe4afc499f5f97c5d6cfd68aa3ebf2f8bad9fc5166937e5cfe67257e24cfafc5d6e9e7efc499f5f8bada9bf126772f3f2f8bbcd6e51267d7
  | 6, 3 => 0xe6eb718fc499f4bcfcbe2ed67efc6e195f97c5d6cfdf89330bf2f8badb23f1ac7d7e2eb6bf3f7e23cfafc5d6d91f8f66e1f5f8bad9fbd978853eb80397c5d6cfd5e936e6eb7593f7e358fafc5d6e51f8c43e9ddf97c5d6bf190932f3f175b3f7e2c952937e2eb727647e24cfafad9fce250fc499f5f97c5d6cfe52ab3ebf175b9f9fbf1266a7e5f170b477e24cfafcbe2eb6d6fc599f5f9bc5d6cfd54932f3f175b3f943b90a7d7e5eb69f3f7e24cd6fc5d6cfe74fc49971f8b859fbf1b0933ebf175b3f5e214fa557e5f175b735524cbcfcbe2eb6a6fc49995f8badb24fdf8d83ebf175b3f7e361347d7e2eb67efc499f4e2fc59fc8df8ee499f5f8b3f9abf1b0933ebf2f8badb9bf1265e7
  | 6, 4 => 0xe5f167efc64a4cd6fd4e2e867efc499f5f8bad9faf10a7d3bbf2f8badb23f1827d7e5f175b736f24cfafc5d6cfdf8e2499f5f9bc5d6e21f8933ebf2f31859fbf1267d7e2eb67f28429f4acfcbe2eb6931449959f8bad9fbf1d6933ebf2f8bad7e311827d7e2eb7256b7e370fafc5d6cfd76853e959f97c5d6d4dd4933ebf176d3f7e24cfa6f7e2eb67f0d7e24cfafc5d6e4ad4fc499f5f8bad9fbd954932f3f175b3f7e36d887d7e2eb67efc6ea4cfafcbd6dc27eaa499f5f97c5d6cfdf8c42ebf175b3f94aa5267d7d6d767efc499f4e8fd0e2eb67efc689f5f8b51a64fdf8933ebf167efc6824cfa6f7e5eb27f107e24cfafc5d6e0ed6fc449f5f8bad9fbf1b8932e3f2f8b3f8fbf1887d7
  | 6, 5 => 0xe5eb74b6b7e224fafc5d6e51bcd8499f5f9badc74f9f8933ebf175b3f8624cfa6a7e5f175b3f7e370aefd6e2eb67afc499f5f97c5c2cfdf8dc26bf175b94b5bf1b07d7e5f1f5b947524cfafc5d6e21f8f6499f5f97c5d6e51d0933ebf378bad9fc31b8937e5f175b477e234fafc5d6cfdf8933e8edf97c5a9d31f8932f3eb67efc5c24cfa557e5f175b557e24cbcfcbe2eb5bcc8499f5f97c5d6dddf893313f2f8bad9fbf1b84f7e5eb67efc6a24cd6fcbe2eb6d6fc641f5f97adca4fda8853ebf2f5b3f5c214fa567e5f175b497e24cd6fc5d6dca7efc499f5f97adbfdadf8893ebf2f8bad9fabd54937e6eb67efc5c24cfafcbe2cfe3eaa499f5f8badafbf1265e2b3f2f8bad9fc69f8b27
  | 6, 6 => 0xe5f175b5349a14bcfadc74f9f8f6499f5f8b3f91bf1267d37bf1781ad9fbf1267d7e5f175b3f5524ccafcbe2eb6c8fc6e189f8badafcfdf89335bf538b799fbf1267d7e2eb67f267b214fafc5d6e4a8efc499f5f97c5d6dadd8893ebf4b5b8e7e24d247d7e2eb67f2e7e24cfafcbe2eb67eea499adf8bad9fc5176932b3f175b3f7b295267d7e2eb6a4fc499f4a2fcbe2cae3efc499f5f8badd24fdf8933ebf2f8db59fbf1267d7e2cfe44fc7b240fafcbae4fe3efc499f5f8badb5bf1b0bd3ebf175b92c73f1267d7e5d3e993f7e24cfafc5d6eaa7efc461f5f5b3f7e3d970933ebf3f8badca3f1887d7d6e31f8933e9dcbcfcbd6cfdf8d44d1f5f8badd04fdca933ebf175b549fbf1267d7
  | 6, 7 => 0xe5f175b3f7e37156fc5ab4fe50fc499f5f9bc59fbf1a4ce3ebf175b3f5e2e90a7d7e2eb67eaa5424cbcfd3e2eb6c8fc6e1f5fa5c5d6e51d4933ebf2f8b749fbf1267d7e6f175b3f7e2dcfafd2e2eb312fc499f5f8b3f913f1207d3bbf2f19569fbf1267d7e2eb67f287e310fafcbd6cfe28b849959f8badc9469f8933ebeb67efc5c24cfa7770072f8bad9fa4c92dc5d6d7df89337979f9799ab4fdf8933ebf175b3f98bf1887d7e5f175b4b7e24cd6fc5d6d4ea2fc49979f9bc59fcf1f8d23ebf2f8bad7e2f9347d7e2eb710fc499f4eefcbe2eb67f037e371f8bad9fbf1b07d32bf2f8bad9fba9266d7e5cfdf8b85aa4cfafd2d6cfdf8d4429f5f8bad9fc3df8933ebf2f5b3f983f1267d7
  | 6, 8 => 0xe2eef5b3f7e24cfafcbe2cfe5efc621f5f8badbb591f8933ebf2f5b8c7e371265e7e2eb6c33f7e24cfafcbe2eb6c0fc55a4dfa5c5a64fdf8933ebf175b719faa9267d7e2eb7253f7e3709afd2e2eb67e93429adf97c5d6dadf88a3ebf175b3f7e361a47d7e2eb67f285524cfafcbe2eb6c8fc621f5f8badd44fdf8933ebf2f5b946f351267d7e2eb67efc499f47afcbd6dd6c8fc499f5f8bad9fbf1767d25bf2f8bad9fbf1984d7e5f175b9481a4cfafd2e2cfdf8d2481f5fa9c5d6cfdf89336bf2f8badb2399267d7e2eb67ebb5524cfafc5d6cfe62fc499f5f8bad9fbf1267d0d3f2f8badca379b84d7e5eb7193f5524cfafcbe2eb728c4429f5f97c5d6cfd26873ebeb71d3e7e24cfa777
  | 6, 9 => 0xd6d7a7cfc7b24cfafcbe2cfdf8a5481f5f97c5d6cfd5e9335bf2f8bada9bf1887d7d6cfdf8ba5c24cfafd2e2eb7293f5924df8bad9fbb952933ebefb5b3f7e3cd267d7e2eb7255e7e24cfafc5d6cfd62933e959f97c5d6cfdf8c826bf175b3f8dbf1267d7e2eb67efc499f4b4fcdd6d7a7cfc499f5f8b3f8fbf1b0933ebf2f8badb6bf1267d7e5f175b9455a4cfafcbd6cfd70aa499f5f8bad9fbf1266a2b3f175b3f7e24cfa1f7e5f175b6094a14bcfd4e2eb728ea499f5fa5c5d6cfdf8d13ebf175b5f9fbf11a7d7e2eb67e93429acd2fcbd6cfe5afc499f5f97c5b2559f8933ebf2f8bad9fc69547d7e5f175b3f8a2f096fadc94fdf8d4499f5c01cbe2eb5f8c13eb7175b3f7e319267d7
  | 6, 10 => 0xe5f175b087e224fafc5d6cfdf893379a9f8bad9faa5267d2b3f2f8bada4bf1787d7e2f135b3f7e24cfafcbe2eb67efc6e1c1fa5c5d6cfdf8dc32bf2f8bad9fbf1b8627e5f175b3f94a8cfafc5d6cfdf8a4499f5f97c5d6cfdf8bc32bf1783adc93f1267d7e2eb6f93f7e24cfafcbe2e5a7efc499f5f8badcbcfdf8933ebf2f8badca385267d7e2eb67efc5124cfafc5d6e0e7efc459f5f8badbf4fdf8933ebeb67efc7b3510a7d7e2eb706fc5ea4cfafc5d6dea7efc499f5f97c5b047df8932f3f175b3f7e32d267d7e2eb67efc499f4b0fcde2eb728ea499f5f97c5d6e51f8dc32bf175b92a5bf1267d7e2eb67f117e24cfafc5d6e49f8ea499f5f97c5d6cfe30853ebf175baa8abf1267d7
  | 6, 11 => 0xe5f175b3f6e214d6fc5d6e51d4933e9ddf8bbad6cfdf8d83ebf175b3f7e371266a7e5f175b7350a4cfafadc6cfdf8f3499f5f97c5d6cfdd89332bf2f8bad9fbf1886d7e5f175b3f4995892fcbe2d5a7efc499adf97c5d6cfdf8d33ebf2f8bad9fbf18a7d7e2eb6a53f8a24cacfcde2eb67efc689f5f97c5d6cfdd4bc3ebf175b949fac5267d7e2f0b5b3f7e24cfafcbe2eb6c0fc49989f8badc9591f8933ebf478badca3a9267d7e2eb5f8f65f214fafcbe2eb728ea6e1f5f97c5d6d4e289328bf175b3f8bbf1267d7e5f175b187e24cbcfc5d6e49f8c4499f5f8bada93f1265e2b3f175b3f84bf1267d7d6d7a7cfc499f4eefc5d6d7e7f29429f5f8bad9fc2df8932b3f175b3f8b3f1267d7
  | 6, 12 => 0xe2eb67efc499f4d8fc5d6d8250fc49979f8badc93f1265e2b3f2f8b3c7e24cfa677e5f175b946e214bcfcbe2d5a7efc471f5f97c5d6d4df8b43ebf175b3f49a14ee6b7e2eb5f88d3e9dcbcfcbe2eb67efc6e18df97c7decfdf8933ebf175b949faa5267d7e2eb7256b7e230fafcbe2eb708fc44995f97c5d6cfe64a33ebf2f8bad7e2f9265d7e2eb6ed3f7e24cfafc5d6cfdf8ca499adf8badcacfdf8933ebf175b3f7e2d0fa557e67175b3f7e370cafcbe2eb67eaa499adf8bad9fc69f8d83ebf2f8bad9fc2126567e2eb67efc499dccefcbe2eb6d71444959f8bad9fbf1ecd13ebf5b8bad9fbf1227d7e2eb67f0c6c24cfafc5d6e4a7efc5924df8bada94fdf89335bf538bad9fbf1b8657
  | 6, 13 => 0x1cbe2eb67e95429f5f97c5d6e29f8933eb8038badc93f1887d6e5f175b3f55a4cacfd2e2eb6c8fc6e1f5fa5c5d6cfd78853ebf2f8badca2a9265e7e5f175b3f73234fafcbe2eb6c8fc6e179f97c5d6cfdf8cc263f2f8bad9faf10a5e7e5f175b647e2f0fafc5d6cfdf8d13e9ddf9bc5d6cfdf8dc32bf2f8badb5bf1126d7
  | 7, 0 => 0xe5f175b479f3f1267d80072f8b899e3f1267d7e5eb7193f7e24cfa6f80072f5b3f3e908540070072f5afc4991048007e5eb6d73f92bf1267d8007175b3f80bf1267d7e5f175b949fba9267d8e2eb67f3e7e361267d8007175b3f6c24cfa2a7e5f167f377e339267d8e5f175b3f7e309267d8006b5f8933e89046007e5f1759899fbf1267d8e2eb67efc7b24cfa218e5f175bac9fbf1649380072f8bad94a14fa247e5f175b3f49a14bc568e5f175b64b13f1267d8e5f175b3f7e37126658e5f175b607e24d205e8e5f175ba39fbf1267d8e2cfdf8f649a40fa6f8e5f175b647e24cfa568e2eb6bf3f7e24cfa6f8e5f175b649e3f1267d8e2eb67f287e3cd267d8e5f167f228fbf1267d80072f8b647e24cfa0570072f5b3f4991054007e2eb67efc499f4ee188e5f175b3f9b3f1267d8
  | 7, 1 => 0x72f8b3f7e2c926057e5f175b3f8624cfa6f8e5f175b3f5524cfa338e2eb67efc6c2a5267d8e5eb6b93f7e24cfa428e5f167f1f7e24cfa448e2eb67f287e24cfa6f80072f8b4c9fbf1267d7006b67efc7b1f484007e2eb67f287e24cfa5c80072f8bad9fa4d0a6b7e5f175b3f94a14fa248e5f175b3f7e38d267d8e5f175b3f7e310fa4d80072f8bad7e234fa5e70072f5afc3e90848007e5f175b3f7e24cfa338e5f175b3f7e24cd64d8e2eb67efc499f4ee068007175b3f943f10a7d7e5f175b3f8ebf1267d8e2eb6d53f7e24cfa778007175afc6c24cfa2470072f5b3f5524cfa007006b67efc7b24c88007e2eb67f267e3d9267d8e5f17593f913f1267d8e5f175b3f7e24cfa6080072f8b3f7e349207d7e2eb7295f9fbf1267d8e2eb7075f9fbf1267d8e2eb725609fbf1267d8
  | 7, 2 => 0xe2eb68f3f7e3d9267d80072f8bad9fbf188447007175b3f94a14fa777e5f17595a9fbf1267d8e5f175b4a9fbf1267d8e5f175b6b7e224fa0d8e5f175b3f7e24cfa298e5f175b946f24d247d8e2eb67efc499f4ee2180072f5b3f7e24cfa097e5f167f3c913f1267d8e2cfdf893481f4ee6f8e5f175b647e3cd267d8e2eb67efc552a1267d8e5f175b3f7e24cfa168e5f175b3f7e24cfa5780072f8bad9fbf1a27d7e5f170b3f7e24cfa4d8e5f167f3e8fbf1267d8e2eb73f929fbf1267d8e2eb67efc6c24cfa248e5f175b3f7e2f0fa4b80072f8bad9fc50ac4270072f5b3f49a08fa2a7e2eb71d3f7e3d9267d8e5f175b6c9fbf1267d8e5f175b94a5bf1267d8e5f175b3f5e2a9267d8e5f175b3f7e24cfa4f8e5f175b3f9e3f1649380072f5b6b7e224fa007007175b3f8f3f1267d7
  | 7, 3 => 0xe5eb27efc499f4e86f8e5f175b3f843f1267d8e2eb67efc7b359267d8e5f175b469fbf1267d8e5f175b3f7324d0a7d80072f5b3f7e234fa007e2eb7253f7e24d247d8e5f175b3f7e24cfa0a8e5f175b6b8a3f1127d80072f8bad9fbf0d6427e2eb67efc5e2e9267d8e5f1767ad9fbf1267d8e2eeb5b3f7e3d9267d8e5f175b77b23f1267d80072f5b3f933f1247d7e5f175b3f913f10a7d8006b67efc499dc88007e5f175b3f7e24cd6468e2eb67f267e24cfa778e2eb67f3a943f1267d8e5f175b3f7e24cfa508e5eb7193f7e371267d80072f8b5a9e3f1267d7e5f17436b9fbf1267d8e5f175b946f24cfa4280072f8b1f7e24cfa247e2eb67efc6c24cfa2a8e5eb67f257e24cfa6f8e2eb67f1f7e24cfa7780072f8badb024cbc2a7e5f1783adca3f1267d8007175b927e24cfa5e7
  | 7, 4 => 0xe5f175b449fbf1267d8e5f175fad9fbf1267d8e5f175b3f7e379b84d8e5f175b3f7e3cd64938e5f167f1f7e24cfa248e2eb67f287e371267d8e5f177b3f7e3a9267d8e5f175b3f7e3b9887d8e2eb6cb3f7e3d9267d8007175b589fbf1267d70072f5b946f24cfa0070072f5b3f803f126447e5f175b3f7e3110a7d8e5f175b947e311267d8e5f175b647e24cfa6f8006b67efc3e9dc840070072f8badca4fd64937e5f175b609fca50a7d8e2eb7253f7e24cfa428d6eb27efc7b3cd267d8e5f175b3f7e24cfa0b80072e7e933e8a80a007e5f175b3f7e2d9267d8e5f175bac9fc5126568007175b607e3d9265e70072f8b859fbf126447e5f1775ad9fbf1b87d8e2eb67f297e361267d8e5f175b647e24cfa628e2eb67efc499f43a1c8e5f175b3f7e310fa318e5eb6a74f9fbf1267d8
  | 7, 5 => 0xe5f175bac9fbf1887d80072f8bad9fbf1389370072f8bad9f910842a7e2eb6b93f7e3d9267d8e5f175bac9fbf1266b8e5f16ad3f7e24d0a7d8e5f175b3f9f3f1b84d8006b7253f7e24cfa0070072f8bad9fb709a2a7007175b3f49a0cfa2a7e5f175b3f7e24d027d8e5f175b3f8d3f1b87d8007175b3f7e24cfa5c7e5f175ba69fbf1267d8007175b3f7e355267d7e5eb67efc6f351267d8004fdf8f6499f40a007e5f175b6ba9bf1267d8e2eb67efc7b24cfa408007175afc4991048237e5f175b3f81bf1267d8e2eb67efc7b24cfa388e2eb6bf3f7e24d207d8e5f167efc5aa4cfa5680072df8933e8900a007e2eb71d3f7e24cfa7780072f8b859fbf0fa4270072f8b569fbf0fa427e2eb67f1a7e3d9267d8e5f175b3f7e24cfa0f8e2eb67efc7b339267d8e5f16fb3f7e339267d8
  | 7, 6 => 0xd6eb27efc79a4cfa7780072f8badb5bf112447e5f175b6094bf1265e8e5f175b3f7e24cfa0880072f8bad9faa8fa427007175b3f7e301267d7e2eb67efc6b24cfa778007175b3f7e3d888427007175b3f7e3d9b84d7e5f175b3f883f1267d8e5f175b3f7e24cfa318007175b839fbf1267d7e5f16f36b9fbf1267d8e5f175b3f7fbf1267d80072f8bad7e11084247e2eb7253f7e24cfa6a8e2eeb5b3f7e24cfa7780072f8bad7e3709a247007175afc4ba4cfa247007167f1f7e24cfa7770072f5b3f6a24cfa2a7e5f175b3f7e24cfa158e5f175b3f7e24cfa468e5f175b3f9e45126568e5f175b607e24cbc2a8e5eb67f257e371267d80072f8b3f8a24cac057e5eb6bd3f7e24d247d8007175afc3e90848237e2eb67ef67724d0a7d8e5eb7193f7e24d207d8e2eb6cf3f7e3d9267d8
  | 7, 7 => 0xe5eb7193f7e24cfa448e5f175b3f94a14fa5e8004fdf8933e9dc0a007e5f175b6b9fc5126568e2eb67efc7b24cfa2b8e2eb67efc499f4ee408e2eb67e93429f4ac558e5f175b946f24cfa4d8e2eb67efc499f4ee388e5f175b3f7e3709a248e2eb67f1a7e24cfa778e2eb67efc7b24cfa1d8e5f175b3f7e310fa568007175b3f80bf126447e5f16c13f8fbf1267d80072f8b3f7e310fa057e5f175b3f772a9267d80072f8b3f7e24cd6057e5f175dad9fbf1267d8006b67efc7b351267d7e5f175b3f853f1267d8e2eb6cb3f7e24cfa778e2eb67efc499f4aa5180072f8b3f7e24cfa277e5f175b3f7e2ad267d8e5f175b3f7e24cfa148e5f175b3f55285267d80072f8bad9fbf1b8657e5f175b3f8624d207d8e5f175b3f7e24cfa328e5f167f3e7e339267d80072f5afc6a24cfa247
  | 7, 8 => 0xe2eb67f287e379267d8e2eb6d33f7e3d9267d80072f5b3f94a14fa007e5eb67efc6a24cfa2a8007175af6499f454247e2eb67efc6c24cfa2e8e2eb67efc6c24cfa5e8007175b5f7e24cfa247e5f175b3f8cbf1267d8e5eb7593f7e359267d8e5f175b3f8a24d12568e2eb7253f7e24cfa4d8e5f175b3f823f1267d8e2eb67ef649a14fa5680072f8bad9fbf11a447e5f175b3f7e24cfa048e5f175b3f833f1267d8e5f175b3f7e3510a7d8e5f175b8e7e24cfa5e80072f8bad5f24cfa2a7e5f175bac9faa9267d8e5f175b3f7e24cfa1e8e5f175b647e3a9267d8e2eb67efc499f4ee6b80072f5b3f7e24cfa4e7e5f175b3f7e3709a2a8e5f175b6b7e3b9127d8e5f175b3f90bf1267d8e5eb67efc6a24cfa2480072f8bada9bf1265e7007175b5f9fa4cfa2a7e5f175b537e24cfa518
  | 7, 9 => 0xe2eb67f288abf1267d8e5f175b647e24cfa108d6eb27efc7b24cfa748e2eb6bd3f7e3d9267d80072f8badca378fa427e2eb7415f9fbf1267d8e2eb67efc499f4ee1d8e5f175b4d9fbf1267d8e2eb7253f7e24d187d8007175b3f7e24cfa077006b67efc6c24cfa007e5f175ba99fbf1267d8e2eb67f3e943f1267d8007175b3f9424cfa2a7e5f175b6e9fbf1267d8e5eb67f297e351267d8e5eb67f3992bf1267d80072f5b8c7e24cfa247e5f175b699fbf1b87d8007175afc7b2f9267d7e5f175b3f8c3f1267d8e5f175bacb5bf1127d8e2eb6a53f7e24cfa568e5f175b897e379267d80072f8badca37926447e5f175b3f7e2fd267d8e5eb6b93f7e3b9267d80072f8bad9fc51264a7007175b3f7e1dc88427e5f175b6b9fbf1266b8e2eb67f287e24cfa448e5f175b849fbf126658
  | 7, 10 => 0xe5f175b819fbf1267d8e5f175b3f7e24cd6668e5f175b9a9fbf1267d8e5f1769ad9fbf1267d80072f8badca3f1887d7e5f175afc5f24cfa2a8e5f175bac9fbf11a7d8e5f175b489fbf1267d8e5f175b6b7e224fa568007175b929fbf0fa427e5f1b5b3f7e24cfa658007175afc3e90882247e5f167f1f7e24cfa5e8007175b3f93bf1267d7e2eb6bf3f7e24cfa2a8e5f175b3f7e269127d8e2eb67efc7b24cfa6e8e2eb7258b9fbf1267d8e5f175b3f8a24cac518e2eb728fc499f4ee5e8007175b287e24cfa247e5eb73b8c9fbf1267d8e5f175b3f7e24cfa598e2eb67efc499f4ee2b8007175b929fbf126447007175b3f3e908822a7e5f170b6b9fbf1267d8e5f16d7569fbf1267d8e5f175b3f7e385267d8e5f175b6b9fbf1266d8e5f175b609fbf126658e5f175b3f9e2a9267d8
  | 7, 11 => 0xe5f175b3f7e3a9b87d8e5f175b297e2f9267d80072e7f1f7e24cfa007e5f175b6b9faa9267d8e5f175b949fb99267d8e2eb7556b9fbf1267d8e2eb67efc6c335267d8e2eb67f287e24cfa248e5f175bacca379267d8e5f175b3f7e24cbc5d8e2eb6973f7e3d9267d8e2eb7253f7e3b9267d8e2eb6bf3f94bf1267d8e5f175b3f7e310fa6f8e2eb67f28923f1267d8e5f175b647e24cfa448007175b3f7e2c5267d7e2eb7253f7e24d0a7d8e5f175b3f7e24cde6b8e5f175b647e379267d8e2eb67efc7b3a9267d8e2eb6d33f7e24cfa778007175a933e9dc54247e5f17473f8fbf1267d8e5f175b3f7e24cfa398e2eb67efc499f4aa548e5f175b607e24cbc428e5f175b3f7e24cfa0e8e5f17133f7e24d207d8e5f175b3f94ba9267d80072f8bad9fbf4fa427e2eb67e93429f4ee568
  | 7, 12 => 0xe5f175b3f7e275267d8007175b647e3d9267d7007175b3f83bf1267d7007175b3f7e24cd6697e5f175b3f903f1267d80072f8bad499fcfa2a7e5f175b3f7e24cfa2c80072f8bad9fbf0fa317e5f175b3f7e259267d8e2eb67efc7b3b5267d8e5f175b3f7e24cfa438007175b3f7e24d067d7e5f16993f7e24cfa568e2eb759929fbf1267d8e5f175b3f7e3a5267d8e5f175b947e24cfa658e2f075b3f7e3d9267d8d6eb27efc499f4ee748e5f175b4e9fbf1267d8e2eb6bd3f7e24cfa778007175b3f82bf1267d70072f5b607e24cbc007e5f175b3f7e24cfa3e8e2eb67efc7b24cfa5480072f8badb224cfa2a7006b7193f7e24cfa777e2eb67efc499f41a0c8e5f175b6bb2bf1127d8e2eb755929fbf1267d8e5f175b94b5ba9267d80072eb93f7e24cfa057e2eb67efc499f46c358
  | 7, 13 => 0x7175b3f7e36126447e2eb6c93f7e3d9267d8e2eb6bf3f7e395267d8e2eb6c13f943f1267d8e2eb7253f7e24cfa568e5f175b409fbf1267d8e2cfe78fc7b3b9267d8e5f175b647e24cfa248e5f175b3f7e371266b80072f8bad9fac9262a7e2eb6973f7e24cfa778e5f175b949fb710a7d8e2eb67efc7524cfa778e5f175b3f7e311867d8e5f175b3f7e24cfa708e5f175b3f7e24cd64c8e5f175b3f7e33d267d8e2eb67efc7b311267d80072f8badb23f1b87d70072f8bad9faf10a7d7e5f175b3f7e24cfa6280072f8bad9fca50a447e5f175b3f7e2f0fa4d8e5f175b3f7e279267d8e5f175b3f7e348fa4d8e5eb719609fbf1267d8e5f1729569fbf1267d8007175b3f8624cfa777e5f175b3f7e37964938e5f175bab9fba9267d80072f8b3f7e24cfa137e2eb67efc499f4ee6e8
  | 7, 14 => 0xe5f175b3f7e24cfa0180072f5b8c7e24cfa5e7e2eb67efc7b24cfa458e5f167f3c7e349267d8e2eb67efc76a4cfa778007175b3f7e360fa427e5f175b3f7e24cbc368e5f175b6b7e224fa6f8007175b3f7e3d964937e5f175b3f7e2c1267d8e2f075b3f7e24cfa778e5f175b3f8a24d20568e5f175b829fbf1267d8e5f175b949faa9267d8e5f175b3f7e2d0fa568e5f175b649fbf1b87d8e5f175b3f7e371347d8e5f175b3f7e265267d8007175b5f7e24cfa5e7e5f175b3f8a24cac548007175b92b5bf1267d70072f8bad7e2c926247e2eb67efc499f4ee5480072f5b3f7e110840070072f8bad9faa9265e7007175b3f7e2a5267d7e5f175bac9ebf1267d80072f5b3f7e3709a007e5f175b879fbf1267d8e5f175b3f7e3c1267d8e5f175b3f8a24cfa1d8e5f175b537e379267d8
  | 7, 15 => 0xe5f175b64b03f1267d8e5f175b3f7f3f1267d80072f8b3f7e37d267d7e5f1773ad9fbf1267d8e2cfe78fc7724cfa778e5f175b639fbf1267d8e2eb6a73f7e24cfa558e5eb7193f7e24cfa4280072f8b3f8fbf126447e5f175b3f7e3710a5e8e5f175b3f7e2dd267d8e5f175b947e371265e8e5f175b3f7e311207d8e2eb67efc499f4aa4a80072f8bad9fa4d007d7e5f175b3f7e2f10a7d8e5f175b3f7e24d206b8e2eb67efc6224cfa778e5f175b3f7e3490a7d8e5f1771ad9fbf1267d8e2eb7256b9fbf1267d8e5f175b3f55299267d8e5f175b3f7e2c926248e2eb7293f49a14fa778e2eb6bf3f7e24cfa4280072e7efc6724cfa007e5f175bac9fca50a7d8e2eb67efc77361267d8e5f175b3f7e24cfa678e5f175b5e7e24cfa5e8e2eb67efc499f4aa4b8007175b647e24cfa777
  | 7, 16 => 0xe5f175b3f8a3f126368007175b869fbf1267d7006b5f8f6499f448007e2eb67efc49978ac558e2eb67f287e24cfa5e8e5f175b3f8624cfa4280072f8badb03f0bc427e5f175b3f9e4a50a7d8e2eb6a73f7e3d9267d80072f8badc43f1267d7e2eb67efc73391267d8e5f175b946f24cfa6f80072f5afc5f24cfa007e5f175b4b7e24cfa5e8e5f175b3f7e2a9265e8e5f175b3f7e2f1265e8e2eb67efc7b24cfa4a8006b67ef6499f454007e5f1713859fbf1267d80072f8b3f8fbf0fa427006b6bf3f7e24cfa007e5f175b429fbf1267d8e5f175b3f49a14fa6b8e5f175b3f7e269207d8007177dad9fbf1267d70072f8b3f7e24cfa307e2eb6c93f7e24cfa7780072f5a933e8a848007e5f167efc69339267d8e5f175b3f7e234fa6f8e2eb67efc4d24cfa778e2eb7593f7e361267d8
  | 7, 17 => 0x72f8bad9fc31b8937e5f175b579fbf1267d8e5f175b3f7e24d007d8e5f175b3f7e2cd267d8e5f175b3f7e24cfa6380072f5b3f8624cfa0070072f8bad9fbf0fa3e7e5f175b6b7e3a9127d8e5f175b889fbf1267d8e2eb7076b9fbf1267d8e5f175b537e24cbc568e2eb67efc7b24cbc5680072e7efc3e9080a007006b67f287e24cfa007e5f175b3f49a14fa1d8e2eb67efc6c24cfa5680072f8bad8a24cac247e5f175b3f7e24cfa268e5f175b3f7e24cd6448e2eb7253f7e24cfa6f8e5eb6bd5c9fbf1267d8e5f175b607e3b9265e8e5f175b607e24d0a5e8e5f175b3f7e331266b80072f5b3f7e2e1267d7e5f175b3f7e39d267d8e5f175b3f7e24cfa288e5f175b3f7e255267d80072e7efc499100a0070072f8bad7e24cfa107e2eb67efc499f4ee458007175b3f8a24cac557
  | 7, 18 => 0x72f8bad7e224fa0d7e5eb73d5c9fbf1267d8e5f175b647e24cfa5e80072f8b569fa4cfa2a7e2eb6bf3f7e24cfa4d8007175b3f7e3d9887d7e5f175b539fc5126568e5f175b946f371267d8e5f175b3f7e24cfa728e2eb6a73f7e24cfa778e5f175b94b5bf1b87d8e5f175b3f7e381267d8e5f175b8eb5bf1267d80072f8bad7e24cd6247e5f175b3f8a24cac248e5f175b3f8a24cac4a8e5f175b3f7e311467d8e2eb67efc499f4ee4a8006b67e933e9dc54007007175b3f7e395267d7e5f175bacb03f1265e8e5f175b94b53f1267d8e5f175b3f7e24cfa128007175b3f7e360fa4d7e5f175b3f7e281267d8e5f175b6b9fbf1b8658e5f175b9449a14fa5e8e5f175b3f7e24cfa108e5f175b3f8a24cac4b8006b67efc3e908820070072f5b3f7e24d0c7d70072f8bad9fb10fa2a7
  | 7, 19 => 0xe5f175b539fbf1266b8e5f175b3f7e24cfa2d8e5f175b3f7e295267d8e5eb27efc79bb9267d8e2eb67efc499dcbc568e5f1763ad9fbf1267d800716ad3f7e3d9267d7e5eb67efc77351267d8e5eb67efc5e2e1267d8e5f175b3f7e3c9267d8007175a933e8a8482370072f5b3f7e24cfa5f7e2cfe78fc7b24cfa6f8e5f175b3f6f2a9267d8e2eb7253f7e371267d80072f8b567e24cfa247e5f175b3f7e271267d8e5f175b6b9fbf1787d8e5eb6b93f7e24d207d8e2eb70b3f7e24cfa7780072f8bad9fbf110447e5f175b6b9fbf1a47d8007176dad9fbf1267d7e5f1745859fbf1267d8e5f175b3f7e331267d80072f5b3f7e350fa427e5f175b3f7e3b9b84d80072f8bad9fbf126467e2eb6bf5b9fbf1267d8006b5f8933e9dc48007e5f175b3f7e24cfa028e2eb6d73f7e361267d8
  | 7, 20 => 0x7175b3f7e24cee6b7e2eb7253f7e24cfa0780072f8bad5524cfa247007175b3f7b1f4842a7007175afc7b24c88247007175b5f9fbf0fa427e2eb67efc7b399267d8e2eb6bf3f7e24cfa118e5f1779ad9fbf1267d80072f8bad3e90854247e2eb67efc499f4ee5d8e5f175b3f7e26d267d8007175b3f7e3610a7d7e5f175b809fbf1267d8e5f175b739faa9267d8e5f175b3f7e24cfa2f8e5f175b6b7e224fa448e5f175b3f7e28d267d8e2eb7296b7e24cfa778e5f175b3f8624cfa4d8e5f175b3f7e310fa2a8e2eb6833f7e24cfa7780072f8bad7e24cfc247007175b3f7b24c882a7007175b5f9fbf126447e5f175b3f94a14fa6f8e5f175b739fbf1267d8e2eb67efc7b24cfa658e5f175bac9fbf1b84d80072f8bad4991054247e5f175b477e24d127d8007175b3f7e24cfa2e7
  | 7, 21 => 0xe5f175b497e24cfa568e5f175b609fbf1266b8e5f175b94a3bf1267d8007175b6b7e3d9127d7e5f16ad3f94bf1267d8e5f175b439fbf1267d8e2cfe78fc499f4ee6f80072f8bad9fc3126447e2eb7293f7e361267d8e2eb7073f7e361267d8e5f175afc772f9267d8e5f175b537e24cfa5e8007175b3f943f126447e2eb67efc7b24cfa368e5f175b3f7e24cca568007175afc7b1f484247e2eb67f287e24cfa258007175b3f7e24cfa6a7e2cfdf8f67724d207d8e5f16f7569fbf1267d8e2eb6bf3f7e3b9267d8e5f175b3f8e3f1267d8e2eb6bf3f7e24d0a7d8e5f175b3f7e321267d8e5f16ad3f7e24cfa2a8007175b459fbf0fa427007175b3f7b2a9267d70072f8bad7e2f8fa4270072f8badb5a24fa2a7e2eb67efc6c24cfa6f8007175b3f7e310fa777e5f175b3f94bf1887d8
  | 7, 22 => 0xe2eb67efc7b24cfa0d8e5f175b3f7e24cfa478007175b3f3e9dc842a7007175afc499dc88247e5f175b789fbf1267d8e5f175b669fbf1267d8e5f175b3f7e24cfa3c8e2eb67efc7b3710a7d8e5f175b3f5524cfa2a8e2eb67efc5e24cfa558e5f175b946f24cfa448e5f175bac7e2f9267d8e5f175b3f7e24cfa648007175b3f499dc882a7e5f175b3f5e214fa5680072f8bad9fc30fa427e2eb67efc499f4ee658e5f175b3f7e261267d8e5f175b857e24cfa5e8e2eb67efc6c2f5267d8e5f175b3f7e24cfa348e2eb7595f9fbf1267d8e5f175b3f7e24cfa208007175b3f943f0fa427e2eb67efc499f470378007175b927e379267d7e5f175b3f7e24cfa038e5f175b6b9fbb1267d8e5f175b3f7e234fa448007175b3f7e11084417e5f175b3f5524cfa248e2eb6bf3f7e24d167d8
  | 7, 23 => 0xe2eb67efc5da4cfa568e5f175b559fbf1267d80072f193f7e24cfa057e2eb67efc7b27d267d8e5f175b84b5bf1127d8007175b6b7e224fa777007175b929fa4cfa2a7e5f175b3f7e251267d80072f8bad7e24cfa1b7e5f175b3f7e345267d8e5f175bac9fc31267d8e2eb6bf3f7e24cfa5680072f8badb23f126447e2efb5bac9fbf1267d8e2eb67efc499f4ee368e5f175b3f8a24cac428e2eb7593f943f1267d8007175afc3e9dc84247e5eb6d73f7e351267d8e2cfdf8ee49a40fa778e5f175b3f7e310fa658e5f175b3f7524cfa568e2eb67efc7b371265e8e2eb67efc7b2a9267d8e5f175b3f8d3f10a7d8e5f175b6b7e224fa2a8e2eb7253f7e24cfa448e2eb67efc7b2f1267d8e2eb67efc499dcde5e8e5f175b3f94aa9267d8e2eb7553f943f1267d80072f8bad7e234fa247
  | 7, 24 => 0xe5f175b3f94a14fa448e2eb67efc7b24cfa068e2eb67efc499f4ba5b8e2eb67f3b7e361267d80072f8bad9fa4cfa337007175b946f24cfa777e5f175babb5bf1127d8e2eb67efc499f4d6698e5f175bacb23f1267d8e5f175b949fbf1b84d8e5f175b3f7e24cfa528e5f175b3f7e371265d8e2eb67efc499f430178007175b3f7e234fa777e5f175b3f8a2f126568e2eb67efc5e24cfa778e5f175b3f993f1887d8e2eb67efc499f4ee0d8007175b3f85bf1267d7007175b3f7e24cfa1170072f5b3f7e3510a7d7e2eb6d75f9fbf1267d8e2eb67f287e24cfa568e2eb67efc7b24cfa188e5f175b3f7e24cfa1b8e5f175b3f7e310fa428e5f175b3f7e24cd6428e5eb27efc7724cfa748e5f1787ad9fbf1267d8007175b3f7e24cfa257007175b927e24cfa247007175b6b9fbf1b07d7
  | 7, 25 => 0x72f8bad7e2f90a7d7007175b3f552a1267d7e2eb6a7519fbf1267d8e2eb67efc6f361267d8e5f175b599fbf1267d8e2edb5bac9fbf1267d8e5f175bac9fbf1227d8e2eb6d73f943f1267d8e5f175b609fbf11a7d80072f8badca3a9267d7e2eb6d73f7e3d9b87d8e5f175b6b7e224fa658e5f175b3f7e24cfa488007175baa9fbf1267d7e5f175b539fa4d0a7d8e5eb7293f7e351267d8
  | 8, 0 => 0x72f5b3f7e24cfa5e00472f8bad9fcf1f8933e912401cbe2eb67efc3e90855000e5f175b3f7e24cfa0d80072f8b3f7e24cfa4402c72f8bad9fbf1bc933e95a401c5d6eb27efc7b24cfb1cbe2eb67efc7724cfa2490072f8b3f7e379267d02c00397ad9fbf1267d21002397c5d6cfdf893429f449200e5f175bac7e24cfa248e5f175b3f7e24d127d3a480001cbd6d727efc499f5c01cbe2eb67efc6e214fb000e5f175b3f7e1f4842480072f8bad9fbf1264415400397c5d6eb27e933e8aa001c5d6cfdf8f67724cfb1cbe2eb67efc499f4bc429007175b3f7e3d926853ec72f8badb5cfdf8933e9d2401cbe2eb67f0e7e24cfb000e5f175afc7724cfa2480072f8bad7e24d0a7d12400397c5d6cfdf89322092397c5d6dae7efc7524cfb200e2eb67efc499f4ee4d80000397c5d6dadf8893eb80397c5d6bf1267d12086397c5d6cfdf893491f4bd200e5f175b3f7e1f4843f8
  | 8, 1 => 0xe5f175bac9fbf1267d15480001c59fbf1ec933e815f97c5d6cfe28fc499f4853cbe2eff5bac9fbf1267d90072f8bad7e24cfa561240038bad9fbf1dc933e9de00000e5f15f8933e8900ae00e2eb67efc49a14fa778e5f175b3f8a3f126923ecf2f8bad9fbf1267d3a1be401cbe2eb67efc4fa4cfb1cbe2eb7593f7e24cfa2490000397c5d6e51bc933eb80001c5d6cfdf87d3b909c01cbe2eb67f297e1f485000e2eb67efc499f4ac558e5f175b3f9f3f1267d2b480397c5d6cfdf8933e88a001cbe2eb67e933e95855000e5f175b3f9e24cfa2a80072f8b3f9f3f1267d02c00001cbe2cfd267d15015f97c5d6e527efc6e24cfb200e5f175b3f7e371265e80000397c5d6cfdf88d3eb80397c5d6cfdf8aa499f6397c5d6cfdf8f349a40fb200e5f175b3f7e2f1267d80072f5b3f7e3cd26923ec00397c5d6cfdf8d2499f600000e2eb67efc499dc88e00e5f175b3f94bf126448
  | 8, 2 => 0x7175b6b9fbf1ec933ec72f8bad9fcf1f8933e8aa401cbe2eb6d53f7e24cfb000e5f175b3f49a24fa2a80072f8b3f7e24cfa2a02c72f8bad9fbf1267d2b14e401cbe2eb67ef3499f455000e5f175b6b7e24cfa248e5f175b3f7e24cfa5e26cf2f8bada9cfdf8933e95a401cbe2eb67efc3e90875000e5eb67f147e24cfa008e5f175b949fbf126903ecf2f8bad9fbf1267d2b092797c5d6cfdf8933e958953cbe2eb67efc49a24fa4490072f8b3f7e24cfa2402c72f8badb04fdf8ee499f6797c5d6d827efc49a14fb3cbe2eb67efc79a4cfa449007175bac9fbf1267d3bc00397c5d6dae7e933e8aa397c5d6eb27f297e24cfb3cbe2eb67efc79b79267d90072f8bad9fbf1267d0c472f8bad9fbf1267d2b12e401cbe2eb6c13f7e1f4851cbe2eb7293f7e24cfa749000038badc94fdf8933ebf2f8badb5cfdf8933e912401c5d6cfdf8f6499f4ad000e2eb67f3c7e3d9267d8
  | 8, 3 => 0xe5f175b3f7e3b9267d2148038bad9fbf1ec933e9be00000e5eb67efc4991000e00e5f175b3f933f1267d80072f8bad7e24cfa6f12400397c5d6cfdf87d2f10a001cbe2eb5f8933e8903b000e5f175b3f7e1f4843680072f8b609fbf1267d02c00397c5d6cfe3efc499f600000e5f175b3f94a14fafcbe2eb6d73f7e24cfa2a9e5f175b949fbf1267d224f2f8bad9fcf9f8933e9be401cbe2eb67e933e9bc55000e5f167efc49a40fa6f80072f8bad9fbf1265e22400397c5d6cfdf8932210a001c5d6cfdf8f649a24fb1cbe2eb67f137e3cd267d9007175b3f7e24cfa772b40038bad9fcf1f8933e9de397c5d6cfe79297e24cfb200007167efc499f4ee0570072f8b3f94bf1267d02c00397ad9fbf1267d26802001cbe2eb67efc49a48891cbe2eb67efc6f24cfa6f90072f8badb5cfdf8dc3ec72f8badd65827efc499f6401cbe2eb67efc499f40d1cbe2eb6bd3f7e24cfa749
  | 8, 4 => 0xe5f175b3f7e24d247d2b480397c5d6bf1b8933e892397c5d6cfe78fc49a48fb200e5f1775ad9fbf1267d80072f8b3f7e24d247d02c00397c5d6cfe28fc3e90a00000e5f167f1f7e24cfafcbe2eb7576b9fbf1267d90072f8bada3cfdf8933ec00397c5d6cfdf89f49912397c5d6cfe7cfc6e24cfb3cbe2eb67efc499f4de2a90072f8bad9fb71267d15472f8badb5d827efc499f6797c5d6eb27efc499f4bd200e5eb67efc7724cfa0080072f8badc74fdf8933ec00397ad9fbf126853e802397c5d6eb27efc499f485200e2eb67efc49a24fa778e5f175b3f7e24cfa6f124f2f8bad9fbf1bcdc499f640000e5eb67efc3e90800e00e5f175b947e24cfa248000038bad9fbf1b0933ebf2f8bad9fbf126893e8aa797c5d6cfdf8ee499f4bd3cbe2eb7096b9fbf1267d9e5f175b3f7e24d0a7d2f48038badb5cfdf8933e9de397c5d6dae7f297e24cfb3cbe2eb67efc49a40fa749
  | 8, 5 => 0xe5f175b3f7e2f1267d2b48038bad9fbf1ec93481f6001cbe2eb5f893481f4491cbe2eb729609fbf1267d9e5f175b3f7e371267d15480397c5d6cfdf8933e9ae397c5d6cfdf8ee499f49b200e5f175b5c9fbf1267d80072f5b3f7e24cfa5600472f8badd64fe28fc499f640000e5cfdf8933e81400e00e5f175b3f7e24cfa4080072f8bad9fa4d207d15400397c5d6cfdf8933e8e2397c5d6cfdf8dc499f449200e5f175b3f8d3f1267d80072f8bad9fbf19c933ec0038badca4fdf8933e9de001cbe2eb6cb3f7e24cfb1cbe2eb67efc49a40fa449e5f175b3f7e37926903ecf2f8badb5cfdf8933e996797c5d6cfdf8933e978ad200e5eb7593f7e3cd267d80072f8bad9fbf1264d22400001cbe2eb6c0fc49979f97c5d6cfdf8933e958853cbe2eb67f3c7e24cfa429007175b3f7e3d9b8933ec72f8badb5da27efc499f6401c5d6cfdf8933e9dcdf1cbe2eb67f297e24cfa6f9
  | 8, 6 => 0x72f8bad9fa4d0a7d2b472f8bad9fbf1dc93429f6797c5d6cfdf8933e9bcbd3cbe2eb67efc499f4ac4d9e5f175b3f9e3f1267d26cf2f8bad9fc49f8933e9be401c5d6cfdf8f6499f4891cbe2eb67efc499f4de429007175b3f7e3d9bc933ec00397c5d6eb27efc49912001cbe2eb5f8933e91049000e5eb67efc49a24fa0080072f8badca3f1267d2f472f8badb5cfdf8933e836401cbe2eb67efc771f4851cbe2eb67efc49a40fa2a90072f8bad9fbf1267d15c00397c5d6cfd267d220aa001cbe2eb67efc499f43b000e5f175b3f6f24cfa2a80072f8bad9fbf1dc9322400397c5d6cfd34933e8aa397c5d6cfdf893481f449200e5f175b3f7e24d0a4480000397ad9fbf1a8933eb80397adb5cfdf8933e802397c5d6cfe79147e24cfb3cbe2eb7593f7e24cfa4d9e5f175b3f7e379267d22480001cbe2eb67efc22109f97c5d6cfe52fc6e24cfb2000072f8bad9fbf1b84d7
  | 8, 7 => 0x7175b3f7e379267d3bc00001cbe2eb67f0c499f5c01cbe2eb67efc3e95885000e5f175b3f9e3f0fa4280072f8bad9fbf1267d37400001c5d6cfe50fc499f5f97c5d6cfdf8d2499f4df200e5eb7293f7e24cfa008e5f175b3f7e24cfa4415480397c5d6cfd267d15092001cbe2eb67efc4995889000e5f175b3f9e3f1264480072f5bac9fbf1267d3a400397c5d6d7a7efc499f6397c5d6d827efc49a40fb200007175afc7b24cfa2470072f8bada3cfdf89322472f8bad9fc51f893449f640000e5eb7193f7e24cfafcbe2eb7593f7e24d0a7d90072f5b3f7e24cfa6f00472f8bad9fbf1267d22092401cbe2eb67f027e24c890000072f8bad7e2f9267d7e5f175b949fbf1267d21480001c5d6cfdec933e8a9c0000e2eb6bf3f7e24cfae00e5f175bac9fbf0fa4280072f8badb4cfdf8933ec72f8badb5cfe28fc499f640000e5f175a933e8a848e00e2eb67efc49a40fa778
  | 8, 8 => 0x72f8badca4fd26853ec00397c5d6d81f8933e892397c5d6e527efc499f49b2000072f8badb23f1267d7e5f175b6b9fbf1dc933ec80397c5d6cfdf8ed499f6397c5d6cfdf8933e8a849200e5f175b609fa4cfa2a8e5f1775add64fdf8933ec80397c5d6cfdf89344912397c5d6cfdf8933e9bc9b200e5f1783ad9fbf1267d80072f8badb5cfdf87d21472f8badd64fdf8933e95a401cbe2eb67efc3e90871000007175afc499f4ee2470072f8bad94bf1267d12400397c5d6d067e933e8aa001cbe2eb67efc499f4a9000e5eb67efc6e24cfa0080072f8badb5cfdf89322400397c5d6bf1267d1206600000e2eb67e933e9dc54e00e5f175b4b9fbf1267d80072f8bad7e24cfa2a12400397c5d6cfdf8ea499f6397c5d6cfdf8ee499f4ad3cbe2eb67efc49a14fa569e5f175b3f9e3f126853ec80001c5d6cfdf87d21105c01c5d6cfdf8f6499f4491cbe2eb67f297e24cfa449
  | 8, 9 => 0xe5f175b3f9e3f1e6933ecf2f8badb04fe52fc499f6401cbe2eb67e933e97855000e5f175b3f499f4842a8e5f175b6b9fbf1267d2b4f2f8badc74fdf8f3499f6401cbe2eb7293f7e1f4851cbe2eb6c13f7e24cfa2a90072f8bad9fbf1267d22c72f8bad9fbf126853e9be797c5d6cfdf8933e910853cbe2eb67efc6f24cfa429007175b3f94bf1267d3bc72f8badd64fdf893449f640000e5f175b3f7e2c926e00e5f175b949fbf1264480072f8bad9fbf0fa6f21400397c5d6d927efc499f6397c5d6cfe4cfc79a4cfb200e5f175b3f7e269267d8e5f176fadd64fdf8933ec80397c5d6cfd26843e8aa001c5d6cfdf8933e9dc55000e5f167f3c7e3b9267d8e5f175bacb5cfdf8933ec80397c5d6cfdf89337912397c5d6cfdf8ee49a24fb3cbe2eb67efc79bb9267d9007175b609fbf1ec933ec00397c5d6cfdf8c4499f6001c5d6cfdf8933e9dc491cbe2eb67f297e24cfa249
  | 8, 10 => 0xe5f175b94b5cfdf8933ecf2f8badb04fdf8933e90a401cbe2eb67e933e934550000072f8bad9fbf1887d70000397c5d6cfdf89335b80397c5d6cfdf8933e976001c5d6cfdf8933e9dcbd1cbe2eb67f297e24cfa5e90072f8bad8a3f1267d1240038bad9fbf1267d3b90a397c5d6cfdf8de499f49b200e5f175b94b5bf1267d8e5f175b3f7e3b9267d3a480397c5d6d067efc499f6397c5d6eb27efc6e24cfb3cbe2eb67efc499f4bc2a90000397c5d6cfe28932b380397c5d6cfdf8932f15a397c5d6cfdf8933e908553cbe2eb67efc499f4ac5190072f8badc2cfdf8933ec72f8bad9fbf1267d3795a797c5d6cfdf8ee6e24cfb3cbe2eb67efc499f4842490072f8bada9cfdf8933ec00397c5d6cfdf8dc3e90a397c5d6eb3293f7e24cfb200e5f175b3f7e24cfa4a8007175b3f7e3d9267d2f40038bad9fbf1ec933e90a397c5d6cfdf893449f4ad200e5f175afc499f484248
  | 8, 11 => 0xe5f175bac9fbf1267d22480001c5d6cfdf8f63e909f97c5d6eb27efc6f24cfb200e5f175b3f7e24cfa3680000397c5d6bf0fa4212380397c5d6cfd26853e8aa397c5d6cfdf8933e934552000072f8bad9faa9267d7000038bad9fbf1ec93223f2f8badb5cfdf8dc499f640000e5f175b3f3e90854e000072f8bad7e24c88247e5f175b3f7e24d0a7d22480397c5d6cfdf8e6499f6397c5d6cfdf8de49a14fb3cbe2eb67efc499f49a249000038bad7e24cfa2411b80397c5d6cfdf87d2210a00000e5f175b3f4991054e00e5f175b3f7e378fa4280072f8bad9fbf1267d32c72f8bc1d6eb27efc499f6401c5d6cfdf8f6499f49b000e5f167f3c7e24cfa6f80072f8bad9fbf1bc9322400397c5d6bf1267d26892001cbe2eb5f8933e890311cbe2eb67f147e24cfa249
  | 9, 0 => 0xe5f175b3f7e24cfa5e8e5f175b3f7e24cfa428e5f175b609fbf1267d8007175b3f7e24cfa777e5f175b3f94bf1267d8e5f175b3f7e24cfa2a8e5f175b3f7e24cfa248007175b3f7e3d9267d70072f8bad7e24cfa2470072f8bad9fa4cfa2a7e5f175b3f7e24cfa448e5f175b3f7e379267d8e5f175b3f7e24d207d8e5f175b3f7e371267d8e5f175b949fbf1267d8e5f175b3f7e24cfa6f8e5f175b3f7e24d127d8e5f175b6b9fbf1267d8e5f175b3f7e24cfa568e5f175b3f9e3f1267d8e5f175bac9fbf1267d8e5f175b3f7e3b9267d8e5f175b3f7e24d0a7d80072f8bad9fbf0fa4270072f8bad9fbf126447e5f175b3f7e24cfa4d8e5f175b3f8a3f1267d80072f5b3f7e24cfa007
  | 10, 0 => 0x72f8bad9fbf1267d7
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xdfcf5a5e687bfb36
  | 3, 0 => 0xe87c4f171e0e1bf0
  | 4, 0 => 0xf659c05dd2d1a12f9c5cbfe99bf6be7b8c29239b6114f49351b0890240fe3d8338d859dd2d4a9e4126221200194e21320fb24cd00aa85069
  | 5, 0 => 0x7af64b6977c0b94772c2242271f1025571ed50ca719f07af6d461d366cd2ad776b0dcf636add093c68e1c18e675dcd546565f20c641d08725cac01f75bb77ffc5b778b7b59ccc1ad5784d478577adb9c567ec8e554d309d7538432aa51e7c2d151104cdd5102bc1f4e8b3cc54cd9098b4ba314e34b48cb6c4a7f681c462ac9234628861544bef61d448873a543eaf6f5437c22b1414ed11140d031ef3ddaa9353d80c1453d33110c3b9471883803606c36433ccf33e00ca53197d602316fbfee2eae707e2c45a3202bbe3b331dc027861c38a5911453813e142e389a140224be1040f5360da280a10bd6756e0bd4adcb0a1f20070731177803ddfcba03600d1d
  | 5, 1 => 0xf1d91ba1ed886dcfea4e06d4e61a367ce0ee3bbfdfaddbf6db80c7a0da806bf4d877904fd231650acbc3f186cbbc10bccaa30c83c3ad6e7bc29e2e98c1dfdb59bf00262bbe7ccc3fbe13cf92bcaa24a1bc5d7f2fba8f7976b5546f0bb3e112f7b394b995aee206e7a5ff437ba5e9a99fa21a4f9ba1c298b89a6d16c697b71aae978ca0b795c39e979441558793127d009250c7088a7edb31877efa9985bb3ba78415c94783c871c1805d77617f827c0d
  | 6, 0 => 0x234a684e21fd463d21ad0d3c215b898e20e1e96f1e9853641e9014c81d42e93e1d06b5d21cf651231cd3ccea1cb3df511c46b9961b394c2619c238c11983b52c1981ec9d1968fdb2193160f4188b58ca1863d17717d5e94e176a265517495f30172aa454150e894814c784c314bf01ff137ca853133420d711d3967410f386270f6d98e80f4481450f37a0430e3df4520dfa59550db8c1b10d7a700f0d5c25270c80dac50c6077930bc290ff0b7844db0b3bd9c30aa3620f0917516708a6afaa0898e45b0866b769075f6b160732c25805b5af59058996cb051cf9c904e44df50419801d03749c840371ee530241d117010082f90095d9ae0092e1b70087256e
  | 6, 1 => 0x40146ae03feb33593fc854eb3f49600c3f326b663efbb0943e8cdc503e552f8c3dd4050c3dc848383d95cc1a3d1d58e03c862c543c5669673c06a4f93b0774123a9519573a60a71b391c156e389970713889998138888308381dc2293687fe65366fcb2d36441815358edc1835182cbc34f5002d3480038d3324ff9332fc37ec323d18db3214178a31a0a3852ff781c72fac13f62f34557f2e8df97f2dbcd33e2d94f3072d8b38152d13a8db2cf5f1152cdd77672b3c27ee2a9cf3782a178e3e2a16cda529c9833b298c1e6c293bf8f52908c26328a80b1428494b91281b687327c2746b27a8402a26b7951226b26cf22662e5f325d96d5424cbb87a23a2d0d1
  | 6, 2 => 0x629c851b6282ee2e6243d18361f79a7e61cb18df6192e0546172dd99615e28bf60fabbb860b8355c60420871601b13005fd914015f606c715e8a8fd15e19ab175e11495c5df6bd8a5da92e265d5f987e5d5b57d85cd1f81b5c6251605c4566585b8231175b13fe1b5a427c1758e40005576e0e2d574e51c1572d3a4956fe319d560af5f554fed6885420f48754159d8f535d295c522afa925207ba8751f91c7250b77d5f5083cfab504812b44dbb16f64cf8ff3f4a3aa0a849dc962a495a301b490b2a8447fd91a847cc9043478c08d74780e328474aaeba471d1c6c462d6741453780e743e86a4a434bf1f74300d98041a73d1e41089ea940c9f2bb4054fa38
  | 6, 3 => 0x8604d6ed8549252c844a414d842ac50383a2b16d80e8f58d808489a980329b5d803112ff7e7ce0c17d4ffc4b7ca506cb7c77365a7c6061e77c1c40f77bb2a1397ab194d17ab09bc579cbb3e3796165077875ba647847761b774b1adf76b30ede764c4d9376373c0d744c67ae73fd9f4c73f30cce7349627a72386edd718b243971009a5c70f44c58702171f76fed0d3d6ed908156de39f256db98d8d6db508d46da831f06d57857f6d34e40e6d03d72b6caa8b0d6ad1d2a16a559c376a1df95169eb38e668f86e4468dd999a68bcb61267bbe41467b6d7256783633866e800c0669c4ebe669bec1e661e890265fa64136458fdec63e58b15635f8fc0634840a7
  | 6, 4 => 0xb100fd89b0a4a043adefe619ad1ac0bcabbc71b5ab0d5c7aaa2bd567a76b5660a6f4b1f1a6a55c53a40e429da3a31958a385c12ca25082b4a0d2f684a06dfae79f29a9ef9efe76dc9eed351e9de4e4019db031d79d66b90d9cb974559c8d50e19b59422b9acdc2739ac901fd9a838c4f9a61ffbc99ad8caa9968bf3f994a1cc9981ec1f097e15ca89765d52d972db932967dbbc5966675c695caa0599490f369943549c194148a9c93bfc8ec93a0d99993708de391f7132b91ae1f7091504c8790d4ace990003b358fcdeb2f8fc482398f5c0f0f8ea1f6568dc5e72b8da7d56c8cf3b12c8ce7294f8c07d5cc8bd8099e8acc6f8289fd2a1a8793bf648688648f
  | 6, 5 => 0xdcdd94b5da8a1da6d99fee68d97a859bd94a4139d836b386d7bc33d5d73bc9ded6e7940dd6e1ec05d670b906d3e09962d298c81cd27a7546d0d8a88fd0c5b2d6d0886782ce8a484ecda2ebfdcb1bcb70ca886209c94d93c2c859dbcac7f454aac7c11f9fc7486564c70ad644c709def0c69515c0c683b57ec6088931c3d81944c2748692c270969ac249e255c1890705c1071cb8c0cf8998c072d22fbe28a975bdbee479bd4de97cbd402a7abce11ffebaa9141eba78196bba33704dba2f21f9b8ab0ce8b83e6ecfb7f74297b7bade40b77602f7b7494734b72b06ebb70e110eb6b1c941b6458a9ab5b515adb4c7ef36b41b3a23b34d5c0bb33415e8b26fef16
  | 6, 6 => 0xff9fe223ff70edddff704965fc346537fa8a34cefa1b608af89d57fbf89482c8f86b8105f81d0b54f7fcacc1f7578d19f6bf0852f633d320f5ddd170f504ce95f34d430df32f82c1f07822c2f07197f4f05f75c9ee22a512ee1a1e99ed69a67aecea70b2ecb98c38ec6a38d8ec540c9aec0a4833ea3723d2e935fadae7aadf7de5fae49be5ecf8cee5d2c94de56c7199e50954bce4083112e3c3ec4fe30ba373e1b3a359e12af01be071c827de33a78eddd62edcdd972988dd550193
  | 7, 0 => 0x1140f4c410f4d042104452cf104340dc1026a74d1007aea90fb65b5a0fa876b80f7bcae00e247b3d0df260fb0d85dfb30d69fe910d65140a0d41e8dc0d1c33200cd0bf8e0cbeb80a0befa2590b9cbb5b0b632e4e0af1235c0aee276e09ab27d40931534e0923ae6f090f5f5a0904ba77087fccb5083c0394082c0ff80826b180078efbd00733d60a07123cf9070f36df06d1bb8e069c31f005e3e7c3055448a80517a4a204e12b2d0462846803ef9c22036c36c7034c9fc002d2ac3802d15a900293f7130257f657024ee0560228c48d022465be020c5a7801e6130201b2d6af019f0e8d0177369b0169787501420c49010db1e500c4bf4d00a04d5200786949
  | 7, 1 => 0x227f1c202270012021fa2bc221a7d7f72164bc7420df379f20c687c12096e542205fb82a204652611fa641821f147ee31f1377ca1eda787e1ed7ae5d1ec8f0451ec56b851ec0e1e41eb7c6a61e7edaa81e380f421e1c2bfa1e0e8b511d123b5b1c13630f1c0ecc271bfc68651b3dd4d01b3d8c8e1b393b941b1161331ac05a5a1ab6fefc1aa236cf1a87a70a1a2755071996170f18c3fe3f187fe1b51869479e1866c46f17ee2a0f17e87e44177a2b3916e9554616ba78cd16b1fab316a6bbfa16974ab4164e80b41638495b1638347d15e0100e15c280ac1547f0f514b4c6a814477a3d1372cc3f12f8306b12e846a9123b3b9911aa797a1153d7dd11479703
  | 7, 2 => 0x2f5d5db92f301c752eff9d632ef06fef2eb701b92e85e9052e6cc0122e5da91d2e36469d2e2a94a92de02b022dd348c72dcd79d72d68e3ff2d4cf7842d071ca02c5c146c2bb842dc2b98b7872b5c9d4b2b12df282af930892af7e9652a600a3229fc7cac29db927429d61b0b29be9d33297bba74296ddcfc294f0cc028e0dbc8289af65e2890df83278ed9b7271c98252700b4c726c04a5b26787ee626540fc9262d652526093281260068fa25e2918625b3fa332578a6992536382b250fe31724eb32d9249ea49f2470a3322424751b241cd5ea23ef806b23d93b7023b8a04d23a5cf95238ba379236b061d22d39def22bf4240229dcaaa2291ce80228645aa
  | 7, 3 => 0x4385cc6a422a361941f02ca341af1de7412f4202412ccfbe40e347fb40b3acb9408d48c03f352b7e3f0fd2ab3e9476fa3e721cb73e4a01173e1979b33dccf7ed3d4d67523d269bed3c38f9a83c1b1d873bf961d33bc17d5c3b6a80f53af1186f3ae07a083ad5c7d53aa231613a50a88e3a4dab1a3a3163f339dde1c439bb85c739b88d5239443e61392bae563851c93f37e605ea37a97382378e43f9376c316436a2da9e367fdd70361792c835ec5b5f35c86da735a47e73350c99a434c009c834a79001344342de3434722d34027c1e33ae8986330403b132ed022c3291bf37325478cc3247c3d132283a8131e0475b31a714dd30ca18f8306b17d12ff47de6
  | 7, 4 => 0x5509274f54d8b6d25494713f54542b6e543b471054316cff54288f315410abf65406536153428982532fcc9752981443525a857d52240c08521bf6f451a0fc48515b13eb4f8ce9e84f54ae804ee8a1504eaf92674dff654b4df9490c4df42bd24df0cf7e4dc93b654db5ecb64d4b17094d00499b4cad7f534c29eacb4c05c2c14b7c9f224afd202d4ad59c3c4ac9c6be4ab0a6374aa7a9cc4a8466744a19bb7c49efe91c49c8f6794965ea204910ecdc490ba9af48e825e648cf9e23487e367b485c445147e608f9468c38e3467c0d4f4656b5424651411845d425d1458455ee456ca6d4455183d544f6175b44ed915144ad6e6744a3fadc440cbf3b43ba5cba
  | 7, 5 => 0x650463db646e801164507150644d32dc6443357b636d68e1635e96656322f0e962abf668626d2d61622768b361ffe89b61ff31fd61f57e3361e815a361a9c79c618a9a4f615fd305614f223360fc7bf360acd588609138646044be6e602537355fd523fc5fcefe8b5f9ad7135f70d72b5f3d9b125f1777115f0935e95e7c3e1d5e63aaa85e40b94d5e2f63375e29ab765da08a9a5d974a875d8ac50d5d301c7e5d1424495c9887335c8c952d5c59d6065ba50b2d5b811c105b27fc735aee7ec95ac8af1e5a52aa9959b137c55918592d5831084958064c0356cf85cc56c35a39564e0fa1564cd9c5563d47fd5625ca2555e5f21255d94bfe55a43007552fd42c
  | 7, 6 => 0x7b20331b7b02657a7a6ec2677a3bb5d57a1df58979507882792cc83078a2cdba7859113477d72bb877bb80ea77600abc7640edbf76019a3e75ab2cb3751741257508e1c074a7dee174680b2d73f936e973044c9072c602c072c58df8721eab8c71d19824719797747164620c71632d28712fbed270ef00b570992a38705cc7557054cce270107cda6fd13db56efca2ab6e7d3e576e4e78116e40bd866e3f76c96e25606a6d39e2736cc7299b6c0383436bde75f46b09368b6aec93f86a90b8c86a40997b6a2889766a1d6d5669e843a569aeef216987dcfe694ca73367d3dc7667a3e8d9678099df67572db466b603086697a81a657a1de0652ed4da6525ff03
  | 7, 7 => 0x8fbb92a68fb09c8b8f07063b8ec3d0798ec0e0678ebf825c8e2135208de189268c40d7d48c28680d8c26046c8bed14738b4e590b8b3a5f758b2b46378b1474218aa7fd0b8a3bf7188a207e4d8928ff6488ffb42588e0429088d61099889c94a0886e5aba87f609b9878129aa86d20c1586aabcaa8698ea148676928285a49511854127408431404e83badc5d83400c4c82cdfaaa816aaaad815f482e809785c58043bfb98041b8bc7fd4b1b27fa99b9f7f9586637f8bcac37f7a010d7f59f3cd7ee344717ec57cf17ebe11e27e15b55b7e0dcb857de427f97d67f4ad7d4e3ecd7d38eadc7d2f20517ce100ad7c84e8077c83a8c77c7f19987c6727787c202984
  | 7, 8 => 0xa437e86ea362b38fa246836fa212ede2a1c613cda1b1225aa1748b34a135736ba1167895a1041937a0d9fa18a08efc3ea078ffeba072ad72a05d71139ef019039ecb6db69ea775279dc2b1a49da157059d9c9eac9d2a1c7c9c8a06e69c0e5e369b8ae39b9b5740779b29825a9b1b5ea29a2e88599a2bd882994ef4949926278b99168e9e9913a7a698ff47a1988a1e5397c7474f97c41c6f97c2bb14965a48949626130b96248ff59550061a954416e294caaeb9946c27599454281493782940933f3d6092f24b6092ca1854928b4f66925b60a5922a4c8b91b937d09132304890bda8ad90b632b390967db19092b3a0903f32ba9022e587901fce558fdb5a05
  | 7, 9 => 0xb7664d5cb6f161a3b6a59122b66db192b6231475b5dc2614b5a1b1b4b59f6a6eb53db540b538bcb6b51d955db4e291b5b4ce369ab4b51984b4ab4606b34219f4b2f6f34ab2b45541b2b035f8b2885833b1e8d102b1c05f6db0dbdfd3b07b3253b03a7e7eb0380906b0272785af262b57aeaeda29ae935fd8ae1b4f76add1d79fadac4067ada6fa3bad472420ad351db3ad0ea464accfc2e2ac67ebf0ac4e05e3ac05d0a0abba2b42ab294074ab246901a9d9aa0ea9c9cf22a9bd5656a9811645a912f540a8d35597a8866397a82f0dcea6336a6ca62dd2dda60cb4a1a60af457a5c0afa3a5686666a54d3b0fa51dc122a4bd4952a49b7b2fa47b9945a4632ee1
  | 7, 10 => 0xcbe4509bcbd47caecb87c6b4cb71ca74cb279075ca88cfa9ca624ed1c9a188dec9106f86c9007beac86cee37c86ad1b1c86313f6c7ef77bdc79b7410c73a25b7c68d99ccc67e0cb7c644a498c60c56a5c5fda023c5924a24c55d8a8dc4843ee2c4505aebc3ef79dac3c91a6bc3058ccfc3053673c2737a7fc263db19c255a1a3c1bd7f19c1848693c16982abc12d2976c0efae25c0963ebbbf9bc25bbf9a46a6bf59a0eabecd91b6be917527be8296b9be59da80bdae022bbd5e3df5bd4d309dbd0b1536bc98b988bc65ca58bc646619bb7e6c19bb5c35dbbb4a82fbbae2b1e4ba4bc729ba194a24b9eaaab4b9bff110b9307575b8831a24b7fffb06b7938941
  | 7, 11 => 0xe5b61d27e4ffbc24e2e9b6b3e193f53de17e72fae105e2abe00f07b3dff54367df575d0fde6f66b3de5cafc8de1bad11dde2f0c7dddee8ebdd838ff4dd200cf4dd1e3ae0dcce3deedc9f35f8dbd8bccfdba68761db33f225db1c4cbbdae457a3da87d5c6da2073abda14e676da0858cfd9a675f1d94ef92cd8acac6fd89d9276d83b605cd7ddf75dd6c141add683c65cd5d05dd2d3eab39dd2e2a991d2b8979cd277c3a2d2037ae4d1b7a653d1763c27d0acab3cd076ca1bd02f3625cfec0070cf540947cf4d1956cf38fea2cf35a9ffcf16dbc4cf06ee13cec80e00cead8b88cea1f653ce75b22dce220d1dcd305e9ccc9674f8cc8be1b3cc5b6b4bcc0fdd44
  | 7, 12 => 0xfff4bca2ff9f3b95ff35e8e3fe39be47fe29bb49fdfd2011fbbfe880fb14b87afaa84002fa626008fa5878bcfa488ef3fa2b28f3f855ab09f7ef0d24f7ddcddff68cd995f65b8a22f62ba44bf60f3460f5b58256f5b273c8f2cf32d9f2c37980f29e17b1f2658af6f23987b5f166306df0b7d5f2f091426df04a31b4ef9c7106eecde0fcedcf7893ed9960caed5a920ded2738d9ecfd6badec32f9deeb0c351bea4945afe8c4ca60e81e6e60e6ddadb6e6a609a8e6369866e61c03f4e5f9bba0
  | 8, 0 => 0x1c25709f1be6619c1bcc21c51b8328391a2beea61a0191af1986c9dc19617c19182206541757bc7217004fd616091848158ab62a149a3047148bf6d11486a87b14556bda145468ef141ef26513e3525113b047101379cd9b12db873b1088a754106984cf1050b23c10409b260f74b3680f4e20ea0e80bd940e4fb8b50e417f3f0e01e1400de931140db4c1470da7baf50d7fac5e0d77857f0d76c7680cffca580cd260b50cc041780c5fb4c20b172fa80a6ce5cb099dfa680824f235079868f0076a49b5050a3367046d79780414db5503cd63e202b6199202883e7f020de1b8016dcc22014df15e0130edf9011295f000de250d00731478006abfe40046e71f
  | 8, 1 => 0x406280f6400ee7e23e9dade73e9009083daf50223c3cbf563c34df3a3c0c633c3b9177683b15cef03a5fe96c3a1bee39384527ab37d8cd5637a253e137526d9b35f247c434b0a7fc3324113b32e12763321f9e9d31e3fe8931d5c513317a79d3316c405d31608b2231068c8b30fae6fb2fc4d3552d21dd342bc7e4bb2b9cfffe2b6d45022afe8f892ac965be2ab77d3a2a950ad329d40014295570fc290dad4228b524ff27c86ce02625bb4825b927b0252a7312251dd74624e1973524bd5bfd2478b27c24188f44237879ae235b4fbf230adf9f2300b10122fca62922ae041620788fb4201dca421eb12ddc1df4b1791de7f64d1d068fc41c8b86661c4fe652
  | 8, 2 => 0x6baab2a46967c2ba67082afa6656f2b565c7801a655c98506502caa0645cca88626d93cf6264b51e61c86f056105122060fb2eb960658b225fab27c35ee8150d5ebb67595c3ff5205b99bfbe5b010d7c5a53c1d35a44098159c22dac5990cfb45950f1a659122a2e58808de45844edd05718d6e35651ed8f55a300195594c6a354d6727354b93f23549ad25f547fd26354314da953f405c653dabe8052caad67502359954f66692a4ee2bc574ebd91194eac42e24b185ace4aad6eae4a4f86e149b3d4d649af714b496bcee648b8297248a138c24804d5fc44e82579444c452942ba19c741d2ba7241a420be4179ed8841040b2841015d3940f323c340b0974a
  | 8, 3 => 0x916943e1913b6f8a90a871e5906cd1d1903509b78ffcfaa28e3a1e4c8c8dea528b31208a8b0ee9708a5dfa538a225a3f8a00cbd889c086078912d886888994d1888972e98811fef18758dc41865afeb985f0f54b8514c83384abef318454fbe982a0e467827c989081e5add58193b2e780697ac6805b32b8801d00d07efbdaf17e54807f7d51b0c97d458f287d20d78e7ce5377a7cbc0efb7c8277537c03ef607bd52baa7b493b557a22df9379061ea478f09b8f78bf78cd788a64f778166bf1769b9c9b7415e3527400d193736897a9723fed65721f221d71fa139a719fd7cf71877820714f526b713dd4086e0c18906d6e766c6cd88bfd6c9eb5a46c0f3537
  | 8, 4 => 0xc328bebec01a211ebfb33fd6be71a00ebd0f9ed7bb2052a9bac8c868b942eb94b92736f6b8f31f33b8777ed1b7ca3328b6032389b5b1ac12b5b01a52b47e50d6b42bd361b06ec013affc86dbaff810b7afaa56f6afaa3173af2bedffae9922c9adfadfd9ade15bcfaca85e22ab4651e4aa94425daa14397aa90f95a8a9015c32a874d702a834aa9da7412e11a57cd773a4f191e9a2a63d0ca22a26a8a227ae5ca1a112a1a0f68528a0a4390a9facf4149f8a30819f19213d9f161c089e1dad089e0f73929d5b89a39d40370f9cfae44c993fb8ef983eef029810b0c79793c34c97383e0896193021960fd34d956fbdb795341da39425c85f937b7d7192085614
  | 8, 5 => 0xff10122aff061810fe62c681fd5bd256fca68050fb60cfe1fa2d26f0f9357504f8bba07ef79cef54f699840ff65c08bef566aea4f5081cf4f4b962fbf410ce99f2f683f7f09f62d2f04f0c7deff21729ef2c4ba9ecce3452eb7e7db9ea3a9133e9a79f97e91ee5f9e8ac9d5be8696b27e72ff55ae68949dbe311e9b8e23c1d7be195c17bde69b789ddb3ec0edda5b298dd778287dc724c46dc6a7cd2dc3e0cbadbb64e08db34783dd9a671bad6ce7d0ed697600fd5fb56d7d58cdd46d511b8b5d2609a95d1b141b7d09d23cacf7084efcb926da4cb35c262c93977c0c8ab97f9c81fd3d7c6de340fc4c66b10c47e9c4f
  | 9, 0 => 0xfd8c2e70fc4a8ea8e0009cf6d5e99f61d5db65ebcf043061c8e7d80ac055872abdf5ef6ab7e8f329b1eed1ecb14186439ed41d538c85317c7c183782757b427b68906bd460d99f9b51f7e0ff51bc40eb42e3220139d9d4113939be7b347272a92e27fb1720ead852154374e006379493
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0xff704965fa385a1ee171772bd4ad5f22c63e3466c477592dbb476184ba3bdd9fa61ffd409c38eaa99968bf3f9904870e8ceea5488c1ac21f82f2e768807c88937bf70c2979907cdd798e695d733fc55871a6100063fc64a6554be9d14dba7e5b444757234427e6d13e552f8c3e1074eb3799100135ff4e9231ba3fcc2baa0eb72a9cf3781f8ae8e01e7ced2a1890987816ae955d15e1176c0edd8d870c1171b00b414c8d0ad6581308e8d4f3067385f1045119d7
  | 6, 0 => 0x933c66508d5b3b708b7e02e08b574f9089a698f08876286087fccb5086d4cc1086a7ff40858ab510788c2fe073a96120733d60a0712379806e53ee406ba1bed06b7d49c06b05c2506a95b690697716306943695068d2c600678afd806765e7506728e8d0655c108064a4e160640792e0607a75806032b4f05e3e7c3059bdb06055f54b40512f07704e2b2be04d86c1104a9564c048e99b50466ce61046621660451b84e0410545d0403b07603e1e2f90398a700035b147d031631f702c6ea6d02a852560290d851028a55c30261a80e023b2f1202208e6d01e5a14c01cba7f5015c2d6300ea120200de250d00d696bc00c8e3450095bf27007ebcee0079debb
  | 6, 1 => 0x13d7c2e41368e16013510998134c00b712bf3b2312af6ad612848dd71283594a126cc73b11d1c78c11b8225b111154dd10efccba10d17c5810afdaf2109f657f106984cf105a16d410460b4410434b781022c77510200b4d101fd7530fffa6e90fb3f3310fa876b80fa767ce0f1100560ed51a210eb5e2ba0ea80d4f0e5965250e54d7dc0e2f93a70e1ffb100df260fb0dbf23310db089540dad0b760d95671b0d83ce850d4474ec0d41e8dc0c9695850c7a28220c7162280c1533230bb057170b98d93f0b97f49c0b0574d40af544d60aec2e4e0ad6e0b40a79584b0a7630720a6232050a3adb4e0a01fcc409b2b54e099dfa680967adf90967031e094f637c
  | 6, 2 => 0x1e6e63e71e251c8c1e0e8b511df79efc1deb23281de7f64d1d71627e1d5f3b9c1d2bbdf11d20e7011d02cd2b1cfc82d81cd2d0a91caf863c1c7b763b1c63da4d1c53b0c41c4e34241c23c3e81bad7f4d1b6f40311b247b1a1b06eaec1adbf3fc1ac05a5a1abaf2171a78662c1a5290d51a4edb3b1a3971331a379fa91a14548d195f6094194e245b1912b28318f1fa1f18de288b18c24ac517d9f597178f16b01779b98317779920172434d116d1ef2216974ab4166985fc160ebf3315ebf66715c567e9159e50f3158ab62a157cab7c156fea6f15393cba152b6534150a031414d543dd14ba3db214ac6453148bd12514625619140f3d6013f1812813dd1810
  | 6, 3 => 0x2a407c8a2a03b20a29cefa2b29a64a15297581cd295a5ec32957ccd8294c9a132904399728d042ac28a712b4287bcfc8283430012829a03e2826e6d9282062462803692e27276a5a26ede2da268700d5267aaaca265205f2262249f12621b72c25a4437925a31334251f333524f60a9e24eb32d924dfb03a24d4575724a532e1245a295d244af430243172ad23b42c9923a60b84238f981323733355234401d12313015922e1968e22d91bfb220443632204037921f1118d21c396e6217accc7217a64892178d2de216ff2a620d2a85e2058a503203e61c01ffd7ecb1fe00f581fd7a9271fbf14fe1faace151ed7ae5d1eac36b71ea250ba1e956fe91e8bc4f2
  | 6, 4 => 0x34a48d173481d78f347e370f3456f5243450b3c8343f01c2343e3d5834258e7334163f9c34027c1e33e76f783382896a336b16bb3316d74a32edc20532cb029432b144f23292c3613277395c3241fadd322648e231e595a331d251f831a3181b311e369430bbfb04309b0323308426fc302c0ef83016c97f2ff825a02fc8bf842fbfc06f2fb93c162f1ee76d2ee9b9092ee881a62ebeaedf2e3609912ddb7fd92dcd79d72db5d0ae2d41c1542ce345ef2cdd03a72cc347922c99489f2c502e222c395f6d2bbcb1c92b9a84fa2b7688692b5dd96a2b2ad8a52b0894e92afffd032ad13a542ac928192a61439c2a5d35462a5a120f2a47e8302a44112e2a426daa
  | 6, 5 => 0x411aedbe4102507640f6653a407fd9d4406ec8b8405628b73fdbb85b3fb7f0523fa572c93f9b7f7e3f953cbd3f92d5e53f627b4f3f45f4d23f3bad383f297f763f10a9d13ee242da3ed18a8f3ed105ad3e88cd1d3e34adc33de7e5c53dc43bcf3db47a7d3db0cab43d7504333d0a96bf3c9500bb3c81fb113c1f6c223c1b1d873b7a31e53b62dd083adbfabb3a7f202a3a5fe96c3a50a88e3a166ddf39fba87739de08433966f43d395dd3453952737638fd1ead38fcb766386d343237fcb67537afdc6a3743e96436fe01df36df000e368596b036639aa6364ab5c5364958aa3615831c36060b2435ec5b5f35912ec43578e05735701d4634e824e734c52379
  | 6, 6 => 0x4e38048f4e2418124e03e24d4dd65d114dbcbf964d5eab874d0a50c14cefca0b4cd837be4c7333964c2b34ce4ad8dfdb4ac162034a44c5164a3cfc4249e7a3bd49d2558f49746a524925114c4923bdf24907e70b48f8d67048f79c7a48a331e0486b6a4447ab52bb47831e894782b90447778a474776f93e475dd60f472478ed46e3c36546c282a74642162046365a6b462256f2461f7c394614286445b95c5b450f7ea644fe2e4344d8624844a3fadc449599b0447ae7734455714644354131442eb30543d71b7943c8f13d43b590d94373dc094349e8e5431c27ed42c5b6cc42ba19c7423ca4b44214c0dd41ef733141d4359241d3e66441491731412165fc
  | 6, 7 => 0x5b876b605b4136785b11cd1f5aa8e4925a8d97cc5a7bf5845a5a4dd15a0cef7b59fac44459d81e6059a9437e59a609c7598adeba5923aba559122a2e5870786b58667095578041d15723d88456fa4b1756ab4b4d562bf22c55fff59255f8027455eab3ee55e2aa1055706cc455657ccc554b76b4552afd60551332cf548fc8cb548b5f90545d38e8541d8d6b53dabe80539a0ed45342e268530432fc52b7b4035221d62e5205081751ec81a851de2d9a51af35be50fdfac350f6f53f50e9a93550e0999d50b717a550b31cb34feb33314fd298414f9c66ff4f33f5aa4f2638cd4efb347e4ee8a1504ed9ab204ec4e5b54e996fbb4e7d6da14e75d2904e6d05bf
  | 6, 8 => 0x6c5e6d366c3309516c0f35376c0383436c0064866bd9c0906b384d9a6b1273cc6ae36ff76a63fcf66a37163d69ebdb7269b326946978b48e694bc93e685363e7680b9eef68052dc367f63f2d678099df677680bd670f80eb66d828c5661147bd6606e07f65b2c36265367462647cb987642cfe2563fe4cf4633c9c6763362d2e632b699062bda60b62bb2c216285fdf66218a0c461a1bfdc61682b896140db3e610c28b260ed415f609904d45fdbd1f35f89a2525f83d6b35ef701ca5ebf18e25dff827b5dc1fa175db34fee5da08a9a5d8c0e705d862c535d61bcd35d3a92355d370ce05cd42e485cbd748e5cb279d45ca068b55c9954715c1afd835bec6c83
  | 6, 9 => 0x7b65002c7b3c0e257ad7d3e27a40c7dd799cf720799bb9147982b7ae795061a478f7db1d78b5490e78a083c7780391c177db9e6e77b0288277acf7a8776bcbda7762f8907748efda7729be3a76ece7c6763642db753e0be074d61d1a74680b2d746568fb73f936e973e1ccc973b9cd3a736fdf467278fbc872343a6c71877820716d6c3b71632d28712ec39b70d278ee70ab7c0670990b157028dba1702830f870107cda6fe2a07e6fd167456fc3bb326fae515f6f607df96f2fd5296f1ef6f16efca2ab6ef28e046eeaf3706ee06f056ecb8dd56eac654a6e9ba4c76e5fe98d6e14d0306e037b1c6e0184306dd48a1e6d945e056d5d1f1c6cec14d26c711802
  | 6, 10 => 0x88f42e0c88f3c22688f33b3588db530d88a3f1b3888786d188719b0d885dbef187cd0d99876e9b20875fc6398758dc418758217087496e4686b93107865255bf8625138d85b01ba585a49511853ee8f48511081184d7fe2a849a1a808486ca3f845fa60c845ee49d8454fbe98431404e83b752fa838a22db8358bde98353b7af834f4767833c36588328c2f382bccb9882ba06fc8211fa4d820a3ef081e5add581cd0c4481383eb880fa5ee580bd34eb80a68c038043bfb98035a4f17f41e7e87f18f97d7e952ff07e6539b47e5f2cae7e48130f7e46e1bf7de07b007d38eadc7d2f20517d19f6bb7cefbb137cd938027cae4ca67cab68057ca3bb6a7be87e4a
  | 6, 11 => 0x9a06d6f7998ffb889903586498f3998e98cbfdda9887fddd97c966df972b346196ba0a4c962641b296248ff596111583960fe5639609cae995ec0bb3954e85f49533ab9c94e2360e949ff611947877e8945725039438776593b6f39e9393f51492751f8b92685c769211b67b91c03ffd91ba8ac691ae356f913b6f8a90e03d6790c4e42490b57629901abf8a900e43b58ffcfaa28fe119cc8fd6430b8fc104b38fa927ff8f9a121c8f4ac0698eba35288e7c1c1f8e1265528d57e6868d01f11f8ce757bc8cd5877a8ccb36a48c6e8d058c2f1b2c8bf95a868bc1f9c68bad49678b0888de8ae54a138ae0d89a8ab81fe68a74927889fcb1ec89801deb8912ee91
  | 6, 12 => 0xabf9ee18ab714352aafc44dca9526b71a923fd13a8e90054a8cfb490a8bb76a3a82f0dcea81c09bda79671aca7497db8a69c6b76a6880cada66a7fcfa628a1f8a60a6232a5faa3d8a59dd06ba58aae3aa57cd773a558ce1aa4cae4f7a45edadaa45aa7dfa437e86ea42488f7a2f1975aa2ae9d95a25c7bc9a22d49ffa22a560aa1f92fada1ce406ba1ae823ca1330beca10fc9c4a0dd4b86a05b4bc2a04c381d9ffbe26f9fc4334e9f98f9409f55866f9f4abed39e9256809e6ee41f9df5a7809de2551c9ddb184b9db22e299d4fb3099d2c2ab69ce22e899cdca80e9c39ce099c07b7ab9b90c8b89b8ae39b9b77ce079b59f7dd9b2c9c899b193dec9a32aae6
  | 6, 13 => 0xc043a0b0bfe2f531bf8d7424bf1f5d5cbe9dea01be7edb57be5e3a02be59da80be0e6d6ebdad56abbd59a3d2bce7c701bc19e0e3bc0d25a5bbc43c80bb8e2d3bbb57b10bbb08a583b9ccf89db9c9f3e6b9b76950b9618414b9594a87b9076d3bb8e8cf0db8c57fe4b850a93fb7b87ebdb6f539f8b639e821b6281bceb6257fc9b6163eebb5b01a52b5a1b1b4b48f2e26b3e5d9fab3c2ece0b349343bb33c33dab2f50801b283c802b27a15c1b26870fbb264f0efb1c63c7cb1778bbeb0e2b233b03d76a3afc5cf09afb287b7afa23cd7af8692d2ae9ea842ae1c1614adf9100ead9cd3c9ad157168accfc2e2ac7b1073ac3176d3ac2966e2ac2766abac0129c3
  | 6, 14 => 0xdaf299f4dae9155bdae4ff7ada85cb57da7d6c00da75df99d95d32a2d8bf5606d836c578d7d58e43d74ff758d697600fd578eeb9d5187f45d49b024bd467be52d3ead36ed354993cd34a7b1ed2f84c4bd1bb50c3d1979075d017b57ccf8433d0cec8302cce2949c3ce0b0c89cd58d3c5cd4ef677cd22392eccfef805cc648694cb8af3eacb35c9ebca429cbaca23d4fec9d58b8dc966d145c8f30392c8e3c2b4c880bc59c7fcc94fc7ed3570c7e9c003c69a8f6dc67e0cb7c6012801c55e81bdc535f4c4c4f6056fc4ab854bc3d1650ac3c91a6bc36cec89c3203679c3119bc7c30e8f6fc263db19c21c0661c1f61105c1bd7f19c14ec3cfc14a30f5c065dc35
  | 6, 15 => 0xf2750f77f2284329f1c349d0f0eec540f0e9fa8bf09bd9caf091426df062796df02da18aeff3b6eeef906dafef8fc923ef7ed840ee6d23bfee021a90edcc9004ed7f8563ed358e3ded2738d9ecf5d78cecf41e85ecb204c5ec9176a9ec489aa8ebeb1aa9eac18e26eab0aedfe92927c8e8311006e7833a37e6c8ee29e6363fc0e62a6f4be61a16c2e5b11143e54dada9e535f640e5158c4de40ef595e3902cc6e31978a0e2ed236de23c1d7be20bf915e195c17be1865380e1850c51e177db54e105752fe0ce5d6be01d88a3e01c7a40dffc4295dfb7c72bdf90843edf0c563cddc41d2edd91e1eedd54c2b3dce09bf7dc1ae18fdba7bb41db2efb64dafd2a36
  | 6, 16 => 0xfff4bca2ff9f3b95fee20615febd7499fd85bb9dfc2ba854fae96ee1fac61606fa626008f9c7841af95a1354f94c6201f9357504f8e79a8bf855ab09f8330149f81fae60f7222d01f71943b5f684d1d5f61c6e7bf5c1e1c3f56bf9d7f3d41f18f39e036af33c706bf3167554f2dedf02
  | 7, 0 => 0x476aa20045b39100450dd2d0443f4ad040e5ca1040a968e0409f99b0404c4ee03dfbbbe03ddd63d03d842e403c7aaca03bcdeb9039c8a7b0387450d03811410035bcd9e034bbf07032af73b0321720c030e941602e72ec402d6237b02d3c16602cb84b302bbb80802a7ed5d028bcc270265d3a10253a5440242cc23023cc06e023161f7021df19a021d153e01e7dd6a01e080c801c4b46b01c0569e01bdb09801909e9e018e6f8b016aaadc015e95e20142a01c013245ac011f77110117d01e01179dfa0117549801142ac900ffc1b100f8c1d300d7504600d6261700cb500b00a45c6800a225d6008b69e8008aaa9c007a2d7a003f9ea0003507e000139970
  | 7, 1 => 0x91214980910556d0909560e090538f708f7354708ebeb6908d7530508c535f9089aac3a0885d2af0881a754087fc3a0087a92bd086f4f42084ac7d907e1879e07df952307d967a007ae85d0077bc3f60763cfa2075b2b29074b5d11074a36db073bd4b70714d818071491a906eee07a06b8f70806b6d90d06a5a764069dfb94068ba46706877a3406803eec06765e750675cdd0067323c6067104bc0665fa5d0662bcf8065a5ec906541da2063f2a71063a2dbc063794930630ca33062c7ced061acd0f06113af305f36fdd05d0a90605b79fab05a974570596ff68059437fd0573ab4c0571e97d055ef13c05499bc10543a97304f38ed304def1ca04d0e402
  | 7, 2 => 0xcdf5eee0cdb36420ccdb1000ccc914b0cb879330ca2175a0c9735b20c7c8bdc0c69e3850c3d61c50c2924e70c1d10880c17d9380c14031d0c1139b30c0684270c02ebee0bf568a60be4732c0bceed8a0bb679620bae16d80baa8f740ba6f52d0ba681eb0ba168660b9d0d810b9885760b7b83700b69e5820b534e390b4c88ab0b1e17670afffe5e0aee5e8c0ae6a5420adbfa780ac657090aab51a80aa71d420a8f9f6a0a87960d0a86f5460a83d80a0a32b89b0a2b6deb0a1db0f50a08dd960a057bbf09f6ab5f09e502f209de831f09d2642109cd447d09b56b0909a1db52099dfa68099de100098c9b0c097f18b209669d5009560288093d3a0d0924d374
  | 7, 3 => 0x1062fcf51055cc1910516a141050b23c1039df4110285f1f1022f5790fec90f30fea639c0fe9d3300fe2afa80fdf60620fdaff2a0fda62450fbde9120fba425a0fb7a5f30fb5e52b0fac5d7e0f98ffb10f8420790f74b3680f5d74390f5a63000f3e57700f2798d30f1cac8c0f0e20c90f0da6cb0ef476040ef2969a0eecb85a0ec9baea0e80bd940e55ba930e52fe290e2e63070e2558da0e1cc9680e1cc6960e1bd4710e0ed3200e03822b0debaf2e0de116c00dd917640daf32000da7baf50da673fd0d9fd3b80d8be33f0d8425ef0d83ce850d7b05e20d7a25d00d77a49e0d6481e50d4af8a20d34922e0d3231bc0d12dfa00d08577a0cf0f1eb0ce91bcf
  | 7, 4 => 0x144b0867144a1b5d14238ca1141c0046141a1fba14161a51140f8f0f140f0ed413fc3a9513f56fbb13ea4cd513e183b113af2a1913aae9551397818e138782c11363f2171349b0ed1349309913481643133f2dfd133d2212131d404d1315fa0812f01a7d12d4749c12c0d0ae12be102812bb919d12b0e1e212ab2549125bbe0c1249be7d123f9757123ef8221238e16c1225beaa121545c611f676f211f0daeb11eb4c3811e6198e11dd088d11d3bcdb11c12c0111a227a2118db2fb118c4606117d9d401169304a116847151151b272114db056110cf50410f4dbf910e3bc9a10b15a6310a68b2b1094954b108cedc1107e44dc106d44d71069b333106984cf
  | 7, 5 => 0x1896b0f3187f9b80187acf661879c219186538db184b618418432f421833d17c1808da5c17fece1817d729ca17d2c25417cd24c417b1bc4d17ab32bc179c48df179630f71791c5491789c943177cea50175d992b175adcd11753fd66172c8ba31725a9ad172434d11709ad0e17004fd616f231b416d97b4416d8446416d82e0b16b38e8c16964991169375b1166c7877165733581653506116377233163702dc162576bc162365851616300a1601cfe615fd097815a61916158c2ec5158359ff157f91d21574a7ef1573fa4615578c6c154374e0153712971506159014f554c014d892e314d3efc11490a8d51486a87b146a2956146765ef145f7d22145468ef
  | 7, 6 => 0x1c64144f1c5313d81c4c49491c48b5b41c4268dd1c3b59c21c0fb0121c0ecc0b1bf7d90f1bf3ae2b1be5d01c1bd987271bc2094f1ba74ff01ba5532a1b82dd711b8030d91b79da8c1b4b58f91b37dd4b1b3743ce1b2cf3771b184ba21b1598b41b100c481afa74f51ad4b5c21ad149021acca5451acb3f9f1abe57981ab964271aaf525d1aa6428a1a9e91eb1a99b3b01a8dbaae1a78dd3b1a6091e31a5ee8db1a5454481a4d88561a2879021a0f3cc719e1f92019bc12f019b9ac9d19b8e3fc199eaec51995c6cd19634af1195cd0e0193e88851938115719284a5f190c8b9e18f1983d18d92e5018d59c6418b7082118b58a4318b283c418a8fd8e189e0f97
  | 7, 7 => 0x2174e59d2174015d2165b71421533c44214878cf21440311214037e3213fc2e2213a9a222135809d21295ad3211912bd2103a39d20ead85220e9bdc020e49d4220c7d82a20a3efff2092927920788fb42048dbac2043bdcb203ff51a2036e8452028cfb6201b0d7d2018d0a820119c7c1fc70ef11f791b291f6dcaa01f63459b1f2e66891f1c90871f0148f01ef36e101ea944f21ea79a7d1e99648f1e8f61481e869ea61e75b3d61e6e63e71e5e35fe1e594e301e4e221f1e2b9d371e16fb621db5eced1dab99971da945201d9235271d7a157f1d6297a71d33f3511d2cc92f1d2a34b11d1397841d115ff81d0e58a51cfc844b1cecfe601ce83cb21c67810b
  | 7, 8 => 0x2721cb32271ad9002703cd5f26ff72dd26e97bd026b2671a26990734265030c82640dd9d262fe26b262d612d2628028e2624fc2626220ec92612403d25e22d8025dfe9ba25cf1db525b242fa25adb3c92521cb51251bebd5250d9e332508085d24f1dc4b24e378952491363f2472d4ab2461ac5d245e6b93245d7d352459c9cf244d6ef4242af49b241fdd6623ed2d8023be9dbb23bbc51b239384cb238899932376a413237425a1236867172365b95b236260b02360b948235347ff230e3e072307bf3222f3ec4122bb0a6622b89f0a22b1cab4227d3406226d7d8d2269285322478b5822273ee821f724f121e3414b21dac9d721a69db921970425217bec5d
  | 7, 9 => 0x2bff26b32bd32d322bc89b992b9f01142b8a005e2b7815362b6fe8482b5fe8d82b5640c62b50e2352b3ec9d92b35a66b2b34244c2b24a47e2b2088962b1f33502ae19a892ae0a1192acbbe702ac965be2ac276502a27c4f42a2282252a07838229fea26729f92f4c29e9720629e4b49c29dde4ea29d4e95329bd271229655d02294b592d294aee91294619a22935563829306c5229187d762912af8d290073f128fc424628c866ad28c009ae28bbb68f289b2dc0288df1cb287ea4632872abf1285487992852a87828166d1d27febf4327dfa58f27d3105927ccac1427949dc2278a9882278833dd277c8607277c3a41275daa272750c8a3274ffa9b274e78bd
  | 7, 10 => 0x301a72242ffc75482ff8c49f2ff7b87a2ff301122ff03db72feb17ec2fe3fc252fb8ce552f898a812f702c282f5f4e552f56112b2f54fed42f3d7c732f25fe9b2f2416f22f0dbb5d2efc43592ef267022ee50d122ed020992ebc62962eb786172ea80e0c2ea458242e9d66dd2e97b8352e9700a32e8533da2e73c2e22e27fb172e1dae8d2e0f762f2e004f572df175072de9fe032de005aa2dd9f72f2dc694ce2dc38e182db468492db087f92da107c42d8da54a2d8519242d8224ed2d6aa2b22d673f862d6737792d45d4842d21cd412d1d0d1e2d1cbc1f2cf8d4fa2cc0a3da2c9d16b22c97379c2c6c46422c5a37a32c5958b92c50f7382c4e73d52c245b91
  | 7, 11 => 0x35996528358b069a35697b0a35534528354c2e66351e1bb4351583f834d3c62134bb4c6a3484fe04347e131b347272a9343f631e342eb40134285189340a661633f442a833e502fb33e0939633cca5a133c774aa33a880be338430a6335fc5233352c755335176c43349e34533434f5333386696332f4e76332c539b3320ef3532fb98d232ee024532d5837f32ccb1fa32bc1e1b32a15e1b32868662327ec72d3257d98e31ea0dee31d4871731c0483031a2e44231a02ae4319b8e5831930b033192220f318a9cad314b233531403d7030cacdcd30bceea930b1df7b30990627309624533080456e30570fee304b1733303940f83036631b30325936302b88f8
  | 7, 12 => 0x3a66640f3a4042773a37ab113a351e7a3a308d593a0bd18039f1418739d9d41139d7fc7639d71fb439b78ae039b3bbcd39b2781b3976f127396b28413940df5d3939e7cc3939be7b391d89263914cc87390f363238c8d85a38a753a038990d2e387d544538677606385f49cc385dab5b384d475f3846ca63382f4c8b381ed65a380a09f73800f4be37fc0b4137fa6f0237ceb14a37bddb6137b0a839378cbba23777801c3776ec8237676776375c35323740db6f3740730d372e9e2036ed612f36dbead836d1f13a36b70fe636ad2af436a8dcda3690e9b43655a4f1365093aa362ff38e361b7853361a3a5835d7d60235d353a335ce41d235c99c8c35b9f1f4
  | 7, 13 => 0x3e3f02433e3e72d83e367ca33e3190923e220a023e129dfe3e0c398b3dfe013c3defe9833ddf83ac3dd8c6a23dd7f8483dcbc0b73dc5c7fd3dc58a483da14df23d9d00823d9719433d9020a33d69896a3d6552553d60ee0f3d4d6f4e3d440a963d32c3c53d08e3e43cf5d2973cea84683cde2c1b3cc1bad43cb6ba483cad51bc3caab1e53ca6a02c3c4ca5583c40272c3c2676863c2502da3c0670113c015fe63c002b623bf285c23be852a13bd5ffea3bd243f33bd152e83bce5c4f3bb219363ba658743b9f909d3b9802db3b927b5e3b8941fe3b7ea6da3b3829203b313ee03b15cef03b0fa0343ae14be13aa148663a85f4823a7ddccd3a7b596d3a7790cc
  | 7, 14 => 0x43aa0fef4394678e438ff80c438440f6436f6ebf436f5ee04344a030433c06d34330aad44308eb3e42e6806942e3220142d880c142b0d45642ab416642955fe842939bb44293526e428207a142712677424790db42390775421d704742060b3c41da712141b873c84184f245416f4687411d81d14116874f4112dc84410f9e33410c2d6d410243b040e9e11440c9bea240c42bc6409798c34081ec12406f442a406c83d7404db5034038267b3ff940e03fd4a0693fd479473fb3f2ac3faddd0a3fa217db3f8de9293f8087043f6197133f4960973f31e5fa3ee324f73edd55fd3ed3d9573ea822ed3ea6fefe3e96e5213e9009083e8ece4a3e5bd9fa3e42b90e
  | 7, 15 => 0x483f57ee4813d4d847df418447b87fda47a45a58475b8961475281cd475169974748714947440b89472730a9471fe94d471694c547086b7546c0d2ec46b914f546b286c44681b09c467aab89465ee604465c3e07465321604643b872463eb32c45fb7e4d45edb74945e3f66a45e172a345bb241c45a3b099459c001b4598ab3b45908d7f458c65e64581a559455ff863454ce68c4545d1e1452a382e450e6f84450dda4e4501d84f44fe3b4944f6f1ac44ea296244e4c03c44e333b944d3654744b1e6264496afa84484882644607815444338b04437a3c3442f2d3f442bd06c44275fa0440f845543e7e57043e6ca3f43e1ced543d3d4d043c6b85443b050ca
  | 7, 16 => 0x4dccae254dcc3b0c4dc417684d6b6a244d685fb34d53db534d3fb4394d387b2f4d25df0c4d2065324d1e9a1c4d18d2454d16318f4d1125cd4cf1d44d4ceea4194caf83244c9de60d4c819cc34c8132c64c736a0b4c70030f4c69e54a4c4ee2fd4c45d5dd4c36f2d54c28b95f4c1ce4cb4c1834494c0f58644bfe81104ba14afd4b28d3ed4b232b024b0c89104b0b04444aeabee84ac48e834aaf1ed44a99a6ee4a96d7ad4a82eae24a591ae44a459a1e4a44f6704a44096d4a37f1dc4a18beec4a07067a49cb776749c2cc3849bd4d0b49b3d4d6497feda7496b8d794942c6ac490bbea0490ba46048c74cea48b4e29c48a7b4ae4867caa1485eb4aa48429845
  | 7, 17 => 0x52fa808652ebf58a52d822cd52cc145552bdf837529923c8529562f85293eaa6528bf040527e3fce526a3880526871e151fc5ab351f7e0ff51ef08eb51ed029751ec81a851bc40eb51b4974551af35be51a39d825193cd3b515fc3f6515db824511f940450d5f10d5090ab1b5082696e5073458550649d0c505ab7875044ee1d503c81a7502359954fe7f2624fcb43744f983c944f95e37c4f759f684f7154824f6156794f5c6f504f145b194f13f8f84ef69aca4ef33b8c4ef145a24ed767304ecdc19a4ebdc09b4eba7c8b4eb2c8094e8f13034e80cf9a4e5e54b84e5bb0454e386ca34e17ddaf4e02c3b34df6cd454df54ef84de9b1ca4de870a04dd24d1e
  | 7, 18 => 0x57258ef05718964f5708ed1a56f5142f56e5be4b569e29de5698e55c568f65af565a0d155650c0c755f33a1155eb6cdf55e2f94d55d9d19955b6d4da55b4e83855a427d35579e6ae55753779556b744055615173555d815a5532e5cf552ddb87550ba41c550aa78c54f32af154cabcdc54b9011154af35ab54a982a8549af0bf548dcbdb5481771d5471a31a5467f18e54644b8c5438f56e542abba75422e681541e7fd5541cc95854002fe953e49dac53e1618753e038c253dabe8053a96e5f539fb70c5398fa655396ee6953909da9538808a95376edde53759118536b451453687d645359e03453520a245337eaf953356fb15332ac93531e5a63530297df
  | 7, 19 => 0x5c119a195c0c9bc55c0494c25bfde45e5be5380a5be205375bcf14f15bc633535bb82f335bb795ca5b9baf7d5b99bfbe5b901ea65b8cf9ec5b81a0f85b80d3265b652e255b58898b5b52fb1e5b30135e5b113d475af905bc5aed4c2e5acb8e025ac70a6c5abe50655a8c6a245a8522475a7ed2885a6e77535a677d7e5a65a5885a64a1035a636b655a4fd32e5a48cd3f5a0e632d59fcda1959da89f059a2a87859950c41597bfda7596f7d31594eb5f8592c1d5f592361a159037717590292e258efebce58b98b1858a5211e5882c436587b3484586b465e5858655f5856a10c584576945839807d582fccb258276aa55821058b58153cb957c16404577af230
  | 7, 20 => 0x623bace462296f1961c75d4c61b0fd02619798336197134361911ddc6190b62a6162e4cf6160020561576c006156a1de6153c994614a4f2c613cc3ad61352e956134f6326105122060fa486f60d99f9b60b3e12f60a38f91609b2adf60658b226057fb0660450dfd6032e1a560228e71601bc03d5ffb1afc5f9c5ee75f8ea0105f8e9bea5f6f76855f34f3355f0c5a1e5ee8150d5ec255e25ebb67595eb2743b5e89679e5e81f9fc5e712e4e5e5fad845dfa4c645df414365ded19a75de1fef35ddc965e5dabc7605d8cbcdf5d8c0e705d7981b25d6cb9085d3f84265cb989b05c9207f85c5a3d735c4d3a2d5c38c5495c3001845c2f84695c2d91435c1d8078
  | 7, 21 => 0x67ec173a67df3f5967d081f767cc07a167b7eb1c6794153b67726069674740756721df3566ec8dd966d29b8966aa2fd5669ade20667ef70666742a66666e091b6645928e6637286665f7640c65eaea4965c3414c65bf731465985990657c0a99656ad747655c985065505c8e652528ee650bedae65005aac64c5929564c47b4764c26bc464a64b05648be12a648a4c6e647cb987646165d1645dfdf3645cca886458719a645868aa645801946449de8a642b060c6414bb556410b2bd63fe4cf463eeece463e51ead63c926c863a3828a6399619e63824a2c636deb846347da7263288fa463222b4762d9978162c89f9962ae91ef62ad6237629695306260365b
  | 7, 22 => 0x6dcb0d2d6dc2ee356d5c40f86d33f4bc6d31ac9e6d28c1a96d26b66c6d253b926d1bcd5c6d0564576cf887006cd9b82c6cccc3c06c9f840b6c92e8816c6e429e6c66dffa6c63e3f76c5c1e9c6c5377976c522b006c51eaa56c5011e16c3dc6ca6c335c2c6c30a9fe6c27d7ff6c2469086c03ff156be405a96bdb3b496bcc73d46b80ecab6b705ca86b4aed116b3d3dd46b13e66e6b0cde606ac76d056ab65bef6a86f9d96a7dbe286a7c4d5b6a595ce56a526a2e69e30ab769c1b81c69aa97f169730736695df197693f4940693b807769371e0d6908adf068d56b3668c6c4ca6892733a68906bd4687a5d5768630f91685e471c685616e068487f986837d3cc
  | 7, 23 => 0x73257ecf730f6f1673087c69730129f872ea522972acfa2f72aae5647282adf17273dc3b726259d772470ddd7208896671e304f171dd0a7b71d65f9171c0b56671bae99b719344e471877820718695e57177ca447174e49e715c59587154f3b271536bb0713f63e6713035ee711e73cf71045a6870eca1c270e7a6f770cf37a170c1669b70b630bb709906f5708f5a07705cbad47051acd470167eca7015e2976fae96e06fa68c616f82c8786f8145896f76106d6f739b896f6670626f5099bd6f4f4a856f1f82ce6f014b376eeb66f16eda689e6e7432cc6e6e20646e6472646e580e246e42b25f6e3e1b486e3a53086e28e1806dfffe906de310566dd50738
  | 7, 24 => 0x78ada03678a2755d789891cd78888286787ff610786548c5781d3fdf7811327f7810250577f1432377e3b68e7795d2f37784d1217750bfea77478d3777475e687745db5a7725aa1776f7175576f4ff2b76e7982c76dd799b76d2ad4a769c2df5767f4e177671361e76648e6576295f27760babec75e1f3aa75b388a275aba6fe75a8b81d75858f9c75834ebf757b427b754e754a752e17f9750a61887500338474f6ca9674e5882e74d373fb74b612af74addae274a7fa17747d996874199c20740ddb92740abc0e7400d19373fb28e373edad5573dfdad873d981e473d5004d73d04dbf73a7ace573868b39737fe4c773789424735c519d733dda0673370d70
  | 7, 25 => 0x7e154c1e7e14f8d07df999f07dd7c4dd7d6a9eca7d65c4db7d5cc7cc7d521c2f7d2bd44e7d0f4f427cbec3257cbbadb07cb5f76c7c8277537c80a6107c7e325f7c656dd97c23bad17c1837827c04d01f7bf9a2607bf323aa7bc120417bb5b45e7ba20e8c7b8142a77b8112ca7b7d03097b7a2abd7b4336137b2f57937b2a46957b18ab657b028deb7af2846f7ae474c57ac1bb6f7a8bb61e7a77baa57a61b19d7a5e7d0f7a2473d17a1e64a57a1a57a379e2557579967e7d796eafdc796688b57963b2037951c4cd794903ab7936c46b793567d779328e83792d79d57918dfa5790b92cc78ffa55f78ff6d3478eed5bc78dfbef078dbb97978d3a26a78c4c3c7
  | 7, 26 => 0x83f1de8983ea889283e690ae83d9a80483d30fb583cfb49583cb00e48395b5ac83821d32837dfbf783380ee08328c2f383264bd38304f5fb8303e50782f2d80182c8a9f182a40f4282452cdf8240eb618237060e820391a981ee2c7a81d5407081d328d281d15c0681bbf03681a55740819a8f618156f17481472d57810f011980cb85c780c5d52980b0537480a2740280a1e6ee808a06588084b6e6807e4b48807c322980697ac68048861c8045059c803cd03a802f105f80116c0f800bf2707ff798e97fd58c0d7fd09ba97fb0f2bf7fa1c87e7f579ea57f4265bf7f3341477f03b50f7ecd7d887ecb136b7ebf26117eb4f5b57eb0e9747e91b32b7e77dbba
  | 7, 27 => 0x8987a09589875e86897813de896f1d83895da1b28957ef5a89575b208943616d893eb9fa892fc5558913fcfe88f0d9e788e577aa88ab6f8e88aa6820887e6a608849d219883d585f88392d6d881a256187fc967e87d4615b87ce407487c3573f8775983687750d638758dc4187347acc872ae83186f8758c86ede72a86a79cfe869e05b08698729f867ba6d0866d90b086540f028652f2488636e5568631f67f862e9b7a85f9f2cb85e46d0f85b0e42d859b5c3e85965b9b858f14778586ec2f858604a9856caf4f854ccbaf85256cb784dee9d584a390ab84a2c50684a0ad6f848ec28b848ebb828454fbe98443a3ca8441d08b843b20bd84162114840f7889
  | 7, 28 => 0x9090444890838e1190442c30903509b790303d07902cfc4c8ff8c4bd8f7ef18d8f5953048f46e4898f39a2b98f2328ee8f2312a48ef739538ef268f08ebd59738e82fd0e8e7b706d8e471bd68e43c5278e3e88bc8e3535a88e1f01a08e0b8e0d8dfc7e748dec70bd8ddeda0c8ddb50cd8dcd482b8d8a6b948d387e0c8d001e118cc3f5558cc22aa28c85317c8c5779a88c4e3db18c495a648c282b578c21acef8c1f48968c084ef78c00c5668b9acf048b7bbfbe8b769f868b63ef998b2ae8978b2918ca8b12da338adda8ce8ab748948a8847bb8a678c328a5952bc8a4ecccc8a4348278a376db58a1c164a89c6273089c0860789bbb13c89affa8289aef693
  | 7, 29 => 0x9672dbdd965f9dfe961930219614e3da9609cae996060f6d95e2937f95df9cd995d7d7f095c99e7a95c7b1a995b5ebd89596dd09958d3d09950489d794f0314c94d7e5b094d482c194cc92f994b3b8b294a2e735945c369d945a63ed944d5a599448cecb9448b6ba942e26c1942a8c7a941ca2ee9411919d93e1fa4393d4e42793c9e49693bcc41d93a96455939b2adf93983e9b937b7d719349e673933a82a39317e26e92eef80d92e6346692d2fec092acbf8092a6072f927a8aa1926cfbd09247296892401c609230a4ae92203f409217048f92168f8a920492dc92004e5491de816991cbf2bd9192f7dd917a86ed913b6f8a91090b3d90b6805e9096a622
  | 7, 30 => 0x9cc332399cb06eaf9ca304749c6669719c593d589c3c9f569bde15109bcafd8d9bc0105a9b9680ae9b8e0b029b437fdc9b071f809aefa0599a9e86c29a78d5209a7692909a638bb99a4ce21b9a4814b499ecc1af99cae19699b78c5099ab7c9b9997dc6a9997d5c8998d29c79978ebf7996f37e19942504f993a42ea99271e489915b5ec9905bc3798f58d6298dd581898a48de09898faf9988693469878c629986a2d67982c609498274bf39821374c98086a2f980860cd97fbfdf497cb1e4597a174c6979877399793c34c977b064b97529b38974d91099717a2cf96bfda8e96b80c5b96b0c8de96ad804596aad0f59695e8a89691be4b968bae709685a787
  | 7, 31 => 0xa3b8f8f3a3a7f6f7a3876320a32c78aca2d57237a2aedddaa2a868a0a2a63d0ca29677b7a2943648a28f6472a247b094a23b7522a1d6e96aa1cd24c0a181d8fda16d369ba167b4eba16740f2a1608f42a12b0576a0fbfebea0f5d517a0e2f2f3a0ddaacea07ece65a0538b00a02cfc659ff8b91f9feed5859fe06ce79fb8f50f9f774d219f1bc17a9ef615159ed5739f9ed41d539ed10ad89ec5d89e9e8787049e6c96a59e690da49e63058c9e5677459e4ed0a19e3f87c59e1f480d9de1c3029dcd330b9dc8732a9dc061ea9dbdae739dbbc1fb9da671939d78ec0d9d4fa00b9d40370f9d2279779d1565fb9d0d9edd9d0c62059d0bc25d9cfd31fb9cf43ffc
  | 7, 32 => 0xa8fd5cf0a8ec3f60a8ddfeaaa8b209aea8afc233a8932357a8798712a856acc2a83e24b2a8355e8ba7d34bc2a7d0f710a77bea8ca77489e9a76ca66aa73d9141a73afc76a72cd488a72c77baa6f136dfa6dbb4eba6d1b221a6b958d7a6ab782ea69ab955a68db0cda670b501a64eca2ca636c8d4a61dbbc5a5cadef5a5c81da4a5c4a36da5a40c6fa57cd773a577a744a553116ba5240447a522287da517f63ba5027707a501b807a4fbe268a4d83195a4d7a1d1a4d36e79a4cf5a09a4bdf210a4a96dc1a47c058ca45edadaa43e4c0ca4233c22a40f88a4a3f4ed17a3eb0479a3e40ea4a3e27e12a3e151f7a3dfae7da3d68f06a3cd363fa3bcd2e1a3bcb555
  | 7, 33 => 0xaf7df278af41a130af37b5bbaf2bedffaedcf880aedb2019aec3d1f4ae89a599ae7a2fa3ae5b68c1ae50bd08ae38b0eaae231009ae118480adeb5767add3d3a3adc3a3dfad831500ad7f7afbacf617d4acbdedd1acb075e2ac80e19eac7055b4ac32370fac2966e2ac0b6e84ac058458ac02351babcdda4aabca0e88abc3ef55ab988196ab8a69b2ab79b9f2ab7186d6ab2f6fb0ab1893f3ab0f763baae1afd5aaded328aabea202aa98a20eaa8a53c7aa7bd708aa788568aa77fd93aa7442c6aa702b22aa6935c1aa34642caa315f39aa1a357baa14397aa9ed9174a9c33594a9b29714a9a6c08fa98d3820a96fa183a96c6918a9415ae6a93bed98a90f95a8
  | 7, 34 => 0xb5651b66b562652db56213c2b548296ab5374793b5189f96b5188b32b50e68c8b508f8ebb4ff54d8b4eb1f3db4bbb7c2b49a0f8fb4536302b41d8f07b3c9f28db3c8492db3885992b3768a53b3408f66b31cb9ccb2fb0f8db2f22e54b2f024d0b2a1b714b29fda94b27caea1b26e12f3b24694f6b23f3350b2266ecab214861ab20c7cceb208cfc9b1fdc1d3b1eed1ecb1ea0e5cb1ab36b5b172a7e5b1418643b140f2d6b10a72a8b1038972b1007491b0f8207db0eb8f5fb0eb4786b0dbd112b0c87b79b0bd02a7b0bc8d3cb0ac13fab08db88bb06ec013b06e52b5b06054d0b04c3f50b04164c3b0329ef9b010bdbcaff810b7afc888ddafb134b8af7e8dbf
  | 7, 35 => 0xbc38c737bc375c8abc31745dbc25914cbc191cc2bc0c4160bbb15464bb984937bb96df71bb5325a6bb4bf364bb25f131bad81019bad54f03bab81c7eba945977ba89125aba6deac5ba69b173ba4c41cbba0a539cb9c50411b9b75459b93efce8b933d3ddb93153f5b923ad93b917d08eb8a5c55ab89ab1cfb8913e5fb889aae2b87e425eb86f7711b8695e6cb856f460b850a93fb847cde5b84642aeb7e8f329b7dfe7e5b7af2d6bb79429c3b77f15afb74c1e75b7352b48b700da73b6e8cd53b6bf1dadb689ed4eb6694f07b637e060b62c6561b622de2eb6135168b600d9a4b5ece4f8b5e96c33b5e6fcf6b5c23bf2b5b01a52b58f8410b588a3d8b573dd42
  | 7, 36 => 0xc4b198b7c4adb45ec498b9edc48c82dfc45f699fc457ea2bc429e806c3e7cb06c3bb9c71c31c7a0ec301ea15c2913e29c275928fc23fa358c23e4c57c23aa1e5c227f392c21ea36dc210d7ecc1ef6c8cc1dab5f3c1af45a3c19ebdf2c185c609c12d72bbc10976dcc0fea85cc0ed949bc0b20827c0acac2ac082130dc055872ac0247a7fc01f4473c01af5ecbf666772bf0f4170bed95624bea8b85ebea4f430be8e6a7dbe7edff3be6b6911be585161be57ed7bbe340294be17ca27be177f63bdf5ef6abdedbd98bde0fb67bda0b58cbd7a66ffbd74973cbd500bacbd36970dbd00bea1bcefaa73bcdecef7bcbb153dbc8076ecbc742a43bc6fcd22bc45a1b8
  | 7, 37 => 0xcbe9294fcbc60c31cbc07d98cbaab100cb926da4cb7f8f9dcb705d7fcb57ddfacb47401bcb35c9ebcb2739d9cb16631fcb10e7f7caa80be2ca91dff1ca8b376eca6f0effca49b19cca2e27c6ca02a7f7c9a3559cc98ae587c9657a82c944ab7ac92bc8afc91c71c9c900372dc8e7d80ac8dc7c88c8ab97f9c84b4898c8453473c83978e0c8231b70c8132ac4c811ec72c7daad2dc7d58360c7ccd8a1c79ce800c79653aac771fb4bc72d905cc720e6cbc6de340fc6c7a3b8c6c1715cc68c38b4c67b4d2bc65fa840c62e748cc61896e8c6012801c5fbf0b1c5f81a96c5c1b846c596c520c59322f3c573872cc56088afc5473c53c4fe6a90c4fcc889c4dc8913
  | 7, 38 => 0xd52e9831d51a04dbd4dae212d4b34c42d40c907bd4075a6cd3f8c389d38adaaed374d75ad35f7faad35e29d3d33d3138d31ba06ed30339d4d2e37a68d2de6d40d2c92c5ad2c8e584d295b14ad2909635d279f976d2799eded2676a31d2609a95d255841bd1cc5335d1b9a983d18013f9d16de0bcd1617615d12c541cd1290dbcd1233925d10ca061d0d48e21d0cbceb1d0a5ce02d0805b93d0664461d057e8b4d0487398d040a866d03eeacbd0379381d00ae15bcffdc9aacf497608cf043061cf016031cef3967bce575219cded8cc2cdda5ae5cdca19bfcdbd775ccdaaddabcd2bef0ecccbaad2ccad8fbdcc94f2aacc7ad8aecc6bd1e6cc4e9a7ccc33dcce
  | 7, 39 => 0xdd0fc0bbdd03dc07dca796f7dc7bc5e7dc724c46dc5bba46dc4f9116dc35261cdc2c01e4dc25b370dbcb8d38dbb5ff8ddbb000fddba8d152db58fd16db34783ddb33e046db28d332db1feb3ddafd2a36daf81d48dae4b893dabc7d19daad9165daa1fc04da905ee0da6aeeb7da64b752da4c822cda05e62fd9fecd6bd9de8f33d9bccae0d98f96bbd97d6980d9679acdd95d32a2d959898fd94fb4a8d939e0a5d8f37adfd8cb8ae6d8967328d873c01bd841a0ced814afadd7de099ed7b3785ad776cbaed726f30fd71f85f8d663b314d6622fb0d64f8305d6458336d630d475d5e99f61d5db65ebd5c79e67d5b5dfc0d54cc780d53dd31cd531ad6fd52fda92
  | 7, 40 => 0xe6641754e602a5fde5eb8390e5e77b06e5e2f4bde5addb97e5aca22ae5abf109e594b457e50c82a2e50a3eaee4be2152e4b4cb75e4a4629fe49d80a5e4560231e43b3094e42d6859e3fa8a88e3e22f13e3c1f1d1e3afc4dfe394d494e38f7b16e3799fcee3743037e36b8892e3693906e314a628e28c34dde25fc309e23c1d7be1ee4aaae1bcfd3ee195c17be16d970ae1665daee16051bae1430925e108909ae0f7a935e095058ae08afb25e0311f7fe031071be01f4fa5e01e5b91e016ff66e011162fe0009cf6df8b2068df687feddf4bf7e3df421012df25401bdeaa9d46de944f64de80bc5cde7f01c8de69b789de61acbcde3de148ddb259cadd2a6be1
  | 7, 41 => 0xefc90f4fefaea7f3ef8efd53ef6cb9c1ef2c4ba9edaa0a49eda00ea3ed9d52aded83200ded716ec6ed358e3ded2a42d4ecf84eb2ece987b6ecaee5deec44ce26ec300be1ebf7cb4bebf33416ebe7c00beba7fde7eba71b0aeb7ec1f1eb2454e9eb1ce040eb104431ea977200ea95f6f4ea7ac361ea4ce380ea1adf1cea11b4fcea066a28e9fe6699e9fc1760e9c5e798e9bc130ee9abd36de972a4fce9605774e9600e28e91ef2e5e8feffc1e8f4b42be8a2505be86f7cc3e855f450e84cafd3e805f7eae7f8a7d2e7ea98a6e7e7ebb8e7d4cb94e7b2ef8fe7ab0f4de79b9895e7752a62e74179b6e73a5ec4e712f540e6f99355e6ef6679e687b4c3e6647b16
  | 7, 42 => 0xf90987e2f87718f0f819aa5af80a7535f804e21cf7a9a1c1f78e2c79f7897856f73998c9f739571ef72a44ebf7280d74f72385faf71c5d18f7013a25f6f9836ff6e5afc6f6accfe8f6a6c3f4f67f0c59f658d84bf632c59df5f9f688f5df8decf5c1e1c3f5ab179df59d7b1ff590d7fff563ad77f55ea6e4f5527f0df50cc7bcf5081cf4f4fc3a04f4d38af1f4b58167f4b437e6f497acbbf48f6582f48bb7f5f4775148f460ab38f4402698f395392ff381ed9ff3467201f3380bdcf335982df2fab59ef2ebab69f2d3932bf2a2f1a6f277ae06f2454f69f232379df2315ed8f194bfb2f191ebe5f10dec94f0b6c293f0b064f2f0975b12f0786fdaf0174fc7
  | 7, 43 => 0xffc9715dffbe21e9ff7064bdff65bcd2ff080a6afee709f0feb04f54fe882aaefe84e19ffe7af69dfe620a05fe5a3ea2fe48eeb8fe1bbb3cfe017a75fde8dd16fde86c97fd8c2e70fd6e72d9fd5bd256fd02e30cfd02ae43fcda3283fcd51d46fc532d62fc4a8ea8fc2ba854fc25822efbc885f7fb770cf4fb6fb766fb34881dfacadc56fabaf7effaa24f5dfaa09ad9fa593347fa4e21fbfa2c6a3cfa22fb34f9586b22f9564d90f9357504f927f70af916f814
  | 8, 0 => 0xa08a04309ebdb2b09500125092fa0fc09162607090ad98d08f86c7308f73547089539ba087a92bd0872c606085e1272084ac7d9083e2abb0836a7ac082ff14507d8f0f307c1deb40793278c07710613075fa7be07332d7c06d4a10706b5d233068f62ed0644431b0617e63905e9753405e0a7e505bdf1830577d0a3055fc3d705495f9e0540acdc053e39f604fe9eb404bf360b049046450454a631043f37c40413f7c603e47f3b03ddf8a003397749032e794b0321720c02d2deaa02545a12023b2f12023a61230238056b0189e0420158bbbb01045c7a00ebb82900de6d8100cd92f600c1da4c00b899dd00b084d1008213cc0037ac000018dd2c00173af1
  | 8, 1 => 0x1580106115777e8b1551790014f566e314b9c6cf1462bca9145f7d2214332865141b836f1419cbc61412badf140be6441386f6e3137204e1132c00b9131c22af13104e3e12d11c2712a75b1d127c0d1912552850120851fd11d1d88811d01b4311a2a76411137f021101c41e10b499f8107e85240fee6a6f0fbb5b380f2798d30f2134290ef2c3240eacb4e20e92f28b0e73140f0e4076d70e3bbc5e0e24d1280ddb0b910daf32000d9f6b7d0d5cb0470d3be56b0d35e6c70d2c34290cfa1c960ce3a1940c859f6e0c7c5c2c0c5049be0c3e92340bd7b74b0bd00dad0bb3c2ec0ba1486e0b65a85a0b64fd180b2a6ba20b2993850a64cf170a643ae40a3be3dd
  | 8, 2 => 0x1f995d341f6dcaa01eeb40381ee4195c1eae64c41e956fe91e8d7e0b1e35f3271e32c8bd1e083b981e0782221dfa53131dcbe20e1dc0855b1d90ce5d1d7eef7d1d7e0a4a1d2354dc1d0dc18d1cf87dfd1cd92ebb1cd1a3d41cbcca2d1c8006ca1c7609331c59441b1c1d05681bc10fb61bbb5a841b4f4f561b3864871b2f53181b28d11a1b184ba21adf64641a83070a1a78dd3b1a73de0c1a68275a1a67b98d19f3583919f04e9219c6c4dc19ac1cc91988ef9719678fbd195342a3192b402918d5444418b58a4318a750cd1884d9661866b64a17ded4c917d982721792595d174287f917419b011722cc2d16e7228116a6462f164caeb516358f38158359ff
  | 8, 3 => 0x2af0b6222aedf6af2ac276502a9d5e432a2be57a299086d8298bea7129860cfb2971b8042954703928ed15c028aa56f72867bbc1284791a4283fedc42813a7c1280a416127baf413279501a8277385372759b559274ffa9b271ff69f260a344226090c9525f302ce25ca34cb251bebd524f646f424e23732247396662440c928242c3cd82410105423d7257f23cfd49523c969c6237910ba2353ef8e2342f58f23372a76231d761923118a2822eca22922e9eb6b22d0bd6922cc87d8228e34cd225ac53f2239d3432209d19c21e7683221d7fc3b21cbe984216ebe182163d27c2147529c211dff0c20e1de6220d7c705208ecb16207c9eca203da2e62017e102
  | 8, 4 => 0x372c3fc836eb9195367185c235976d0c3549db89352e2a5c3504ed1c34d0a83334ce7dfc34a00cf7347c53183477f59b345b5df933ff95e233fc92fb33f442a833f2621c33e7513633bda9ef338d7836335fc523334f4752333e00b9322c9c643211652731b3a4e731a832a4319a664031695f9d315e6d0d314651d030c4797b30bbfefc30270e302fe0b9ca2fc44b4a2ee6632b2eb09cc82e9f1a022e97843b2e402b722e06a5692dc694ce2d7eb65f2d6425a12d4211c82d17b1c32cfe8baa2ce940be2ce5cc8a2ca5f3622c91b97a2c89ff622c87e8562c7b3ab82c2ea6ad2bf899752bf09ce82be5a4bb2b8df1b82b4031802b3a2f9d2b00ede02af4fe91
  | 8, 5 => 0x4112dc84410dc2ff40c863e5408cc3d1406c6b6f405819524003b0793fc26b603f6e3bb83f1d96c23f1cb1063f16798a3f15bd663ed8eb393ed789053e75c25d3e4fc0b33e41963f3e3f48e83e3944cd3e3190923e0b1cca3d70ba303d1b38973cd7defb3cab3b713c8c6c9d3c7b23013c369c323c184fef3c1289173bfdefc83bfafc1e3bdf20f43bd8e72a3bb6621b3b871b053b66303d3b38d1943ab3211d3a944df23a50f01e3a4ebc2a3a2fa8e23a2d2dad3a05752039f6b43839e9825539c9d50c3976f1273960505639126c7e3906702438e726bc38e097ae388dcca53878c85f3827ee0d3810fb8d37fb621437b3d72f3797dc023763afe43751041d
  | 8, 6 => 0x4cd27fc54c98e63c4c58b0ad4c45d5dd4c4488a44b90ba874b11f0af4b0b20564af599194ab0cd164a8961ff4a7a18654a76d9e449f9e12749e94c6949555fd049037f7548e733bc48bed9b248b258ef48b221a548a9effc48938a1b48685c0e485649aa4827d8a547e94ede47ab52bb4798003a475c30d8472e7e7747283cfd4726c7da46d85e8846abdce9465818dd46332378462b12df462486874618a1c045fbdd3f45f771e245c1b375452200974510a4ff44e2351a4493f36c4418190b4404551e4396e01d43078f8a42e6806942e35aba42dbd62342d1e15342bd074f42a55cae42868dda4279d6044255766841b954a34179bcf2416f4687416b837c
  | 8, 7 => 0x5a4fd32e5a376bf659ffe03c59fbe69559c099e659a1cb1259868d98595b672e58c8d45758c343a458bb519858b6f0545894d29f587d84c258243a84580f5fc2580dde4e57edc10f57e926fa577513cf5760eeba5704611556ba446356661e475633740755b0186455753779555a86205539458555265a02549420bb546ba13c53f6f41853bb540453a4418f5392afef538572bb5358d4d1533f63ac52df7c0652cf2707529923c85289589652335a2e51f39fd2519ed554517b26a4516c8299514654295111f170509dfff54fcb43744faa22814f82f0914f82b7604f7777b04f3e2dc94f0a01ab4ef289aa4e9b85bb4e94a4f84da98e344d5ee8f14d1e16e6
  | 8, 8 => 0x64c26bc464b99d7b648737326462b50a644bc561643090c86425cba3641b04216410b2bd640412ce63edbcfd63d9eb8963d4f62763c2292f63b6c33463adfcdd638bafba6373ede5636ca9f06332ef67631ce292630997f962d8b2b462a76eed628916b8626bced9620e5e056190b62a60a608e660a201046097cf70607c86716079009c602079f2601d7a365fb9fdae5fa4d81e5f9b69385f941f8d5f7d64a05f3bbf1d5edbf8195ebbab095eb2743b5e97f68d5dfabd505dfa4c645dd164a65d918e7d5d88d69c5ce442d45c68973c5c547b085c51b5f85c31bbaa5bfde45e5bfd8f8c5b7e9ad65ab747e55ab618ce5aa291025a9be19e5a5e36e45a583a11
  | 8, 9 => 0x7363f5347332229672edec7072b0652f72903af67212fac571c8d40d71892d897179741c715c1a0770f3e5f970de5ed77099da54708e54b0705ab8816f2c5a3f6f1918b96f08fe476e0f76f86e09454e6dd1fc7e6dcb0d2d6db0ea2f6d29fdc26d257f696d24b0d56cef759b6cacef1a6c4845716c078e116bd1d05a6b8e49d56b122f7b6ae8ba686ac4f2876abd067b6a9e37a76a8f7eed6a8dd1136a8d91556a81586f6a6fc41c6a0cf10a69edbb7d699b0e9a6998abfb6926c826691c4c0168fdbfec68eca5f068a3ec4867ec173a67daac39678dbf0567624c8066ee380766c6fe0366a25c4a663728666622c69765a7f1b46568cfe165266fab652528ee
  | 8, 10 => 0x819c95a7817e227c811e8cb680f3754e80d3927180cf09a480a6062680056adc7f99ef7f7f2258ab7eeda17b7e584fb77e2ce4147e174a9b7dec1d2a7d86cba47d7f986b7d27c8ce7ceecddf7ca5bef37c05a95d7b8c35067b8a58867b803d507b65c4107b55b4627b1cf2827af43a037ae6790d7ad3bdb17aa6ecf27a9692c779d919fc79c4b23d79a6637a797593ea79544009793ff9c278e924f978dbb979784884eb783b872477ffe71077ea4f6177a41266777a559477623a57773e5d8b76d9ba5776c3ecaf7608015a75e033d1751961a774ec57d074ea299274b641e67492c59d748ffe80748a949b743f0c2773fb28e373cc1dbb73971f0373789424
  | 8, 11 => 0x8f46e4898ed411f98e8c43ab8e8444958e5b58088da4a0398da34f8f8da08ca58cc7c5708cb9acb98cb65e248c96af358c91e9898c7af5e38c59be348c02962a8be55dee8bdcf9e08ba359878b232f738ae75af38a83d4e18a3401928a319f478a02fe10893a5f5588e3b4d688abe5ba888204a78873cb3188553b9e884555a28829c9218810e07687669892871d45c08706f82d86fb144f86e8295986e1b17486afaf73864bd7ce862ad06985cbfaf585af0ce385544cfb850c6a9c84cb029c848ab93c847e8d6784677c8a842f0dc18427055183e2842f83ae581183a7478f839a5b0b835cdcbc83530d0e82abde0182703ded826cb84981a8ce8d81a1662b
  | 8, 12 => 0xa05d76a8a0120929a01080109ff6874a9fe10f919d90fc569d73e40d9d463d239d34bf6a9cd4a2cb9ccc07609c4f5c8e9c2d8d1f9be3c7889bd9afbe9bbee8a09b99ca9f9b9120009b8041769b659e819b4e3c859b42428999fc660d99b818a899a79b599997d5c89982eaf0994f1a64994468d69905bc3798c63ac89802775197fa38e1979b58a3975135ef97188d8f96bfda8e96a5c512961003609525ea32950f3b3b94fcd59894c3cbe1944f7e2993c2b97093b962639322a3da930dde619309a8f892e66b1392dbf52d9299023c9275bb0c92168f8a91be907d918d9c9d915b0a6b913dc06e91341b44912708dd90d52f4490c4e4248ffb37228ff8c4bd
  | 8, 13 => 0xb1de8627b1da5124b0f56c2bb08dea2eb06ee884b035bc26b02493b6b020f96fafbc3e86af74ec45af260a10af1db489aee2f3eeae219d89ad7f7afbad4d1b5daccc3484acc67250ac3eaf1eac08488cac06c499abe0c65eab887303ab724194ab5c56b6aab81ef7aa3fce94aa2d017ca97efeaaa92eeb01a8ec3f60a8cb6c2ca8667fefa856acc2a82953faa8140e8aa7ed4b39a7a4a166a740fcbaa71401f5a70d01f3a6b9760fa6aacc1fa670b501a63c6279a62f3f7da603838ba55cca38a50e5701a4517c53a3a58a7da36c5929a330d7a2a2f89961a25bdda7a219cce5a2197813a1f99f92a1b2aec7a1943298a0d3306ca0bf54d2a0ac8890a06f0b52
  | 8, 14 => 0xc1f11431c149ce2ac0efa638c0e63171c0a0eae3c03029d0c0285a94bffbfdb2bff50283bfe0fc02bfc24c01bf993866bf90143abf5be81cbf100d5abee42264be833bb1be17ca27bde8fa0cbdd4b347bd829587bd392e7ebcf0c3dbbce2d9c6bc23e9e1bbe79520bba33fefbb9df91bbb7ddf0abb60d124bb477f8abb354a2ebafdfe12bad22a6dbacfcfa2bac284faba949c4ab9e80642b9b91e99b9b116d9b96f5902b90bd2f0b8c595c8b850a93fb82db93ab7b85af0b7ae280bb711c482b68033b8b5d464eeb5b50a7ab54842c6b476c6dbb44a24b8b43b8b8cb3efe003b3ede505b381a6b7b340995cb326933db2f024d0b2c8d7a1b1eed1ecb1e6ca2c
  | 8, 15 => 0xd53dd31cd477408fd405a20ed3a829acd3833d98d32d3fffd279f976d2781cf6d1ab700dd17670d6d1706509d1269f72d103437ad0c31960d0b224b7d00ae15bcffd0e34cf6427dacf511c5ecf043061ced11fdccea57d58ce61e7fbce4d24e7ce2cc8fdce234b17cd80bcb2cc8d94e3cae6eb23caa1a423ca91dff1c9ca4098c9657a82c95bff45c9054ba2c900372dc8e7d80ac8b6410cc8988117c888a0d0c80e3117c7dbda26c7cc73b7c78b1d3ec6c56eabc5c03c17c4f802ddc4f615b3c4f0e310c4eb4ad0c4ba2247c4abe8d1c4776ec2c476d9c7c404dde1c3e7cb06c3d7592cc3a2b42bc31187b3c2bcb9dbc29e5fdac29c82b9c2795133c26c78aa
  | 8, 16 => 0xe89cf02be7cae9a3e7b2ef8fe79cd046e7752a62e70ad7efe6fbc93ce68af3d9e66e16dbe6647b16e599c291e4dc7b0ce45822c9e439958fe4302c8de3016284e2e7efe7e2e760aae2a2ceeee1ffb00fe1f58345e1bce15be1818708e16a250ce0c0605de0152f3adfdc89dbdfd71a47dfb3be4fdf46d827dee2234fde944f64de2c994edd5649f5dd17c87bdce1acd9dcd90103dcce02e4dc957bb0dc6412d0dc480f84dbb000fddaad9165da905ee0da6a469cda41b0e6d9cab7a8d99765f8d98f96bbd93e8c61d905b277d84e36bed841a0ced8327811d81a0aa0d7da7904d7ccae9dd7852c68d76a8646d6bd07fdd6622fb0d63a1f08d6011ce1d54cc780
  | 8, 17 => 0xff8b4189ff823013ff53bb8dfec64c93fe6c91c6fe49a1c1fe25f891fde86c97fd9a9d90fd510901fd02ae43fc4a8ea8fc1f0c10fa660d3ff99bd50cf927f70af802b2b3f5c1e1c3f57b8747f56b327ef55cf908f547d686f51ce90df4bf6639f4350797f40563c6f3e69ccbf39e85fbf39b6382f3833b80f3380bdcf32e0685f2cb3e35f2a2f1a6f1fcaee5f1c76d4bf191ebe5f0b02ae4f0559d3befd60c0cefc77d4aef2b7e2fef10c195eee6c193eeb4bfaceeb29575eea9ec6cee85de92ee85c37eedfdd747edb29d47ed83200ded28ea7aec6d350cec5cb156ebd223c1ebb2ee0feb773a4ceb1b118eea9e2ce3ea0b25a9ea066a28e8f4b42be8bb30b8
  | 8, 18 => 0xfffe3a8afffcb939ffccff60ffc21532
  | 9, 0 => 0xf7c0f4dcf5c1e1c3e49264a9ddcf75e4c1fff3ebb1a50c55a85a4709a1649e5495c6afa98aab6e5f807e4b48805f7c747be40b6477cfa2d26151ff544faac722388dcca528166d1d2675dec51c0587e806716fb1
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0x148107c010a40a852048110840103e4540201c408240e851048180000000645482014008040a002004168862102a00402054288240c0000001b0aa0100a1441206c48804098d5208090a4090221080207c290040c0020041500201028000000400280202002144100000000500c0207c8a80402852048129284903001401050010820e002144131aa410080148101c8a904028010081400a8081e15402014210040e001044190a40902504c1204
  | 6, 0 => 0x12003044031aa4101645402010028020c0000000c0000004000000094090040190214808004288200148107000000104110080b00429028014810100000001943248030aa010100040105c6a90402000000218a6210080000004629884060000001400a20828000000900000009853008000001081800c9101ca1004020021441000a0082800000020029020e0000000f1aa4100b14c42010008020b812108070aa410121484200c6a904038810481c0000000614c02000028220994304801826010100000009000000038032480000a208263540201c8a904020000000c0000002800000040010020f8530080c000000061540201
  | 6, 1 => 0xc01924058032480000428820000000800000010c53108040000001e40412024090040400410414000000480000008000000100032041f0a60101000851060000000a00500418006088200140105c48804080052041f0a60101e40852000008220c00000020000000000000001c81824000021041c000000300000005000000060021441000a408380000006c2a80402000000271aa0101000411060000000600000008004008280140106000000018810480b1a42101640c9200c81824008120080c000000400085100000000080030041f0064900801401060029020e8120080c0000000624c0201000000099030480f102090180000004
  | 6, 2 => 0xc00000000000000400000000c69084000000000c002008280140107c6a9040200000007126010162041200002802040052040400a4083801441050000000c000000100000001000c9106c81824020020041c00a2082e508520000180206000000000040882650852000008220d8d42080000a0083e3508202c298040000000001926410080144104c6a90402000000170a60100e2041203000000080021041c0000003304c020100000010005004198260100801081070000000d812108080000003000000030000000f8032480f206490180085106c2a804040040041c00a4083e50412000000000185300803086490080040105
  | 6, 3 => 0x28020e0000000082201008000000200000002005004080000000000000030029020e00000008000000380000002c290040d855008059264101000000060008220c0010441800a4081600c9203c88804020000002400a008280000006000000020000001c0000003801481070010a208000000071a42100314c4200c2a804058d2108031a84100800401054090040200504410000000000000007000000000050041c00a4080800000036499040200300414004288200080100c8a80402005004171aa4100800411060000000c002004140042882324c82000008220d85200818004008300000009c0a0840200500418000000100000002
  | 6, 4 => 0xc408240e0050041f02421000000000940900401915208040000003614c020100288208005004180020082e34842010010a208005104140042083800851046298840185500800000000280040104000000000000001c00a0082e35482010010020e0000002000a0082e3548202c48804099032480f2264100a148120400000008005244180020883214842010000000c0000001f102090180148107000802060052040b1a421000000000600000000000000000000000634842020028020c00000008000000180145106c6a80404000000031020900615482020000000d443108171aa4100e50c92000008220e00000024000000000000005
  | 6, 5 => 0x390104800004288363484202c81924060042041c000000000144105c6a8040385400800000000100085105000000120051041000a4080800000000020020b8d500804000000180085106ca10a400000000110a42100800811040028020c0052441b0242100615402020029020e0050040b1aa4101001441040000000a0052041f1a42101800000050000000a0020441000a20820000000100000000000000231020903e14c0203000000020000000c00a00808000000100000001855008040000003600c920340900404005244110240101800000066499040000420400006288190440200c6a1040000000010006488200000002
  | 6, 6 => 0xc4980402002004030aa010080140105c2a904038530080800428826154020100000006000000080000000640c9203c8182406000000131286100801401060028020d852008180000003800851040028020b802148171a841008000000700290204000000040000000614c02030008220e00000015926410000000007002882080000002000a088200000002000000098810481c0000004000851040008020800400400000000080080107429084038552080b2064900e50852030000000000000024000000100000002a018040e0050040800a20828014010500000007843248031820900e14c02030028820800524413006490180000004
  | 6, 7 => 0xc8182402004004180020880640c120362988406c932080c002088300000006c6908404000000018a621010000000900288209881048080000002000000030000001000000018002088300000000c6a804020000000c0000003001501030008020a0000000c00208832048020000000008005004140000000e2440204c2a80403915008040000000800000060000000c005104170a40103000000080028020cc13008000000003000801050000000985400800004088200148107c6908406005004170242101001441050000001185300808000000180000004c498040200510410004008380080106c6a1040191520804006408380000009
  | 6, 8 => 0xc22124028521080000000020000a103000000060000002000a0083800000066098040200214410000000461548201c408240e0052041c0000001e4548202c690840600000010000000000140106629884040000000c000000364041201429024098432480f006490000000004c2a804020000000f1a4210080000001000000000021441000a488200149106000000098d2108030aa01010008010500000001803248008220100e0085205c6a904020051041000620828000000000280204000000030a8010080000007000000060051041400a0082800000090028020c0021041c0000000000000020010020c0000000322a4100e3484200
  | 6, 9 => 0x100000002000a2883000c01056098040081200800000000280000003000000000000000000a008362041200c4880408003244180000004b04c02030028020d855008040042083e40c9202c6908400c932080f1aa4100800000050010a20800100417102090080084107c0908402005104100000001800000040028820a002144100000001801451060021020f803248080040083b14c42000028820a000000271aa4100800000050000000a8521080c0042083800000040028020d9030480c0000000000000030008220c0000001f22a0100801401070028020b853008080000001000000000010220980324808002008280140105
  | 6, 10 => 0x28020c0050041f0a80100e4085203000000080000000322a010100040105000000118810481c0000000000000060028020a00500418004288300085106000000100000000c00a0082800000030010a20a000000170064900615482010010a20988104804000000200080106002882080000000f202090080084107000000079410480c0000001800c41040010020a00000000004288200000003c010a40a0052041f10209000008010000280202005104118a6210000081104c2a80404000000000000000800000030028020a00214418822010080000004001082078810480c0000001b04c0200c810a40400510414008008280080105
  | 6, 11 => 0x10a20800000014000000080000000c810a4060000001b0aa010100000000001022098c1048040000004000411010029020e0000000c00a4083e504120000000002c9320800000000380000007409004038810480b1aa0100a04802010021020e0000002000a2082000000040029220994324800000000300000000000000040050041c0000000e4085201000000079410480c8220100610c9200429084060050041c000000180000006c4082407903048030a60100001401070028820b853008040064880000000010020020a002144180000000800c810700000006c13008032064900801441050010020a00000000000000180148107
  | 6, 12 => 0x6298840000000000000000200000003c810a4060000000c002088300080106001902078c1048000000001800000050028020f9410480d8a6210180140105002822080021041c0000000650802010000000a0021041f0a60101800000030010820e0021441000a008300140106c608240680100814004008280081104000000000051441800a008380084107208804078d420808000000080140105c29804020054040f0aa0101600c9201c69084078032480400840838000000920880400000000100000001800000000000000600400414000000462041200c2a0040389300800000000480000007002882080000002400a2082e1548201
  | 6, 13 => 0xc6a904020010041000a2082001481076298840200000000000000200084103000000018021481400a208200000003002882080000002400a2082000000000028820a0000000c000000000080105429084000052441b122010200141104c010a40ac130080c000000180000009c40824020052041f182090000100105001022080000001000a2082000000000020a20c0000000000a008280080100000000120000000c00a2082001441040000000389300800000000180000000000000060051441b1a4210080140106000000000000001400a008363548202002882080010041000a4083801481070000000000000018000000200000000
  | 6, 14 => 0x80050041c004008280000005c6908406005004140000002000c1100c69084040020041b1a42100000000040008220c0021441000a20828000000500000010000000099264100801401060000000cc5310800000000180000000c898040384324805024010000101104000802080020041c0000002e20412000028820a0000001000a008280085104c010a40a0021041c0040082800811040000000400000020002088300000007c81824020030040c000000180144104002882080021441800208832048020100288208c531080c000000000081104c4980400002044100042882000000060028020c00000001024010000140105
  | 6, 15 => 0x28020a0052041c0000001e24c02030008220c0000000c00a0082e00c9203c48804084110080f0a60100000000030008220c00200414004208380085100c620240200000000002008200000000000000060020041f0a6010000080105c01924000000001b02421018008510400000009812108010240101800851060000000800400414004008300000000002922088010081502401000000000400000001803248000000003800000000000000c0050041b0a4010361500201c4082400002144140040083800401040028820a0000000c0040882001401070000000000000000004008380080105000000018d5208070a6010000000006
  | 6, 16 => 0x8020800510410004008280149106000000060000000c0000001e34842030010a20d9121080400a208265041200000000080020041400628818014910442908402812008000000000214842000000000c0000000328209019044020000000000c531080c000000200000004
  | 7, 0 => 0x42100400c9320804000000200000009000000080051041000000038000a10300000012000000200001080800c11000000000d94200808000000180000001002102000000000c006408080012100000000100003840c0082080800000050028820a00210400000000361500200000000100000001800000000004110100000005901048000000001000000090000000c00000010000000200081104c2192404005004080000001000000060020020400000024000000480000005000000040000001800000020000000420880400000284000000003058062000028020e00000018006088000081101000000040050040712a810000000001
  | 7, 1 => 0xa120088000000000000c510300000008812008080000001801481070010a20a000000140000002614c02000000000c005004080000002000c0100001922058032480000428800000000600000004000000210240100000000020018a2020000001400000030000000100000012000000240000002214842000000000e0050041c00030808000000400000008002144040000004800c51030010020a0010040400000000380a200002182040000000800a0081000000000000000800000018000000180012102c2a804020000001b1aa4100000000040000000a0054040c0000004800000080028020c00000018000000480000004
  | 7, 2 => 0x1822040000000c00a008300000002c6a904038d500804000000000000009c80824000031440c000000300000003000000004110080000000026340220000290202003144000020881000000040000000e000000158260100800000070028820a0052040b28609000004010400000002000000180020880000000070000000d8d5208000000003000841070010a20600100414000000380000006000000080020041800a408080000002002902000000001400000020010c101001802020041040b102090000000007000142020020440400000000000000500000008000000000000002800c9103ca19240000000018000000200000005
  | 7, 3 => 0xc2aa040000000010000000200000004000000120030040aa0a01000008110400000000000000171aa01000000e101090044000000001320429000000610200100202000000100007081604842000000000985200800006008080000006000000020000000c00a4080801401010000000c00200407182090000000001c2a804020010440400000028010410500000008000000200040080000c41030000c202000000000000003000000040000000a0003840c0000003068c5200002802020000001400a008280000008000000079432480000a2082800121000000000e0000002000000040000a103002a020600000008000000300148101
  | 7, 4 => 0x21820600104400000000300140106002802020a008800000000300000004000000080002840f0064901000121030002c2018432480800010808000000400000009855008031260100000000050001c2060000000c000000000000007c2980400000000140000000800000046098040000048404000000100000004c01924000041440400a4080e40c92010019020f903248040000003000000070000000c000000100001081000c1100000000120000840d8a62100650412000010a20d903248000000002000000040000000400214418006408180140107c6908404000000080000002800161000020020400048404002088180000005
  | 7, 5 => 0xc6a10400004004000000003000000010000000e00000014000000080084107000242020000002000050810014c103000000120052040400000040000a10300000000000000199264100640c52000000000f8530080400a00808014410500000002000000180000001000000040000000a00000018004288080148107c810a40400000000000108180140100ca2004000051441b1aa4101000000040900c400000000100020880800000060000001200500406a080100000000040020020c00100406a0a4100000c5102000000080000001c0000003b04c020000000010000000130a60101000801000000000e00000020000000380000007
  | 7, 6 => 0xc0000001000420818000000500000013883148018260100800000060000000e000000100060081800c91010018220200000018000000200140103000000120020040000608806154c200000000120040040c000000200000009000000000000001400090800000e1010010a207853208000020883e15482010000000c000000032020900001001050000000a0000000814031000014410500000009943048000000000000000060000c202000000040000002000000000000000800000025024010080000004c60824000000000000a4083800000020000000e0000000c000000180000004000242000000002000a488200000008
  | 7, 7 => 0x80005081800c010000000002000000140020883600c92000028020a0050040b1aa4101000000060000000a000000100000001604842020000000a00000004000000400000007002022020052040b28609000000000600182204005004072042900000061000000000e000000100000002001401000000000a00324400000000300100102001082024110080400628808000000700290205903248000000003640c12000028020e000000040082080000c0100c688040016048800000708180104105c81924059030480800000028014410400000008000384040001081000c41020000001200510410000000280144100
  | 7, 8 => 0x629884000000840000400838000000900000000000000240082080000c4101c810a40200000024000708000148102c49804000000001800a208254108200000000098d54080000a40838000000660980402000000180000003614c02010000000c00520404000b08180000004c01924020000001000a6081e304120000014206004204040020881000000080028020c0000000c0000000e35082000019220600000010006288180000002ca1004000000002000a4080001401050000000c0000001400408800010410300004202005004050a42100000000000b0144000000001c0062081a04802020000000d9421480000a008080000009
  | 7, 9 => 0xa82904000021441800a8081e3484200c408240400000018006008180000007000000100050041c0000003001481020000000a0021440c0020080800c4103000000080000000400000020000000500000006005104100000004314c42020002c20000000013102090000000003000000020000001800a408180000003c2a104000010041400a20820000000942908402000384080000001800c01070000c203944208000000003818022000001c206000000180000002800000060b01c4000000000400000010008510400102204005004040020082800000070000000a00104408000000400000000ca1924018d210800000000180040100
  | 7, 10 => 0x10a20c0052041c0000004000000040028020a0000001800000036200e2000029020e001044000000002000c01000000000c000000200000003000000080000000a000000130a601000000a102000000080000001400a00838000a1030000000a005104100000003001481076490840000000018000b080000000040000c2000010041400a4083800000080000000c00000024000000400000003001082020000001000a40810014410300000012000000100080080e5041200000000100020041400a0080800000030000000c0051041000a0882001401050000000e0020440800a0083e50c92000000000c00000018000000300000006
  | 7, 11 => 0x80002840c0000002001081010000000c000000080000003b24c02000019020f901048071aa010080000005000000120052040400000038000e1020000000c0000002400000040000000400000006002004080000004000000040000000a0000000000000020000000300102208000000200000002e3504200ca19240000000010000308000108100000802020000000800000038694820000000012003044040000003000000020028020c004004000000002000c510062988400005044100003081e24c02000028820a000084030a60100000c81000019220481200800000000280000004c69084020000001c000000300140105
  | 7, 12 => 0xc69084000000000000200828000000500000012000000180064881000000010019220200410408004208380002100000000080000001000000028000000800000008000000171062900000c91010028820a0000000c000000380000000000042000000001400000030000210120880400000000200000004104402010020020600000010000000380006101c2a904040000001400000028000000600000010005304000040080800c510109014400000284000000003e30412010000000c000000200005080610c9200c69084038d2108000000004635482000000000c004104130a05100001401020000420600204400004288100000008
  | 7, 13 => 0x210206003044080000003800000070028020c0052441000a20820008010200000011855008040000003800801070000000c005104132820900214842020000000d901048040040083801491060028020e00000024000708000148102c2990400003204080001080800000040010a20800210404000000100040105001002000052040b0aa6100000000050000000385300800002088362041201070144000030440b204290000150100c0908400001004159264100000000030000000800008400000708180000005ca10a40180324800000b081800000080000000c000000080000003000021010000000800104404000708180140101
  | 7, 14 => 0x629884020050041c002088080080106001082020052041c00a0081650c920000000000000000200000002800000010000000c000000100042880e1548201000000080000001800000018000000700000006000000140000003000000000001c2060050041b204290000000001c21924000000000800000028008410700280205943248000000002801401020000420400000024000000200000007c09084020010441b1820900000021010000000e0003840400608818000a1000018a200000000180000000800000060d200400002004040000002000000080028820a000184040064881800000050010a20400510410000000000040105
  | 7, 15 => 0x1c20000500419926410164006200002902020000001b1820900801081000d2104000000001328429000000000800102200000000200000003800000020000000e0020040400000000014010500000008000000040003080b24c8200c2a8040400000012a0a010000000008c40824018d5008002401100001401050028020e0000001f1a42100000000090028020e0050041800a4080e40c92000000000f902148080000002640c12000028020c0000001b1aa01008014410400080200004104140000002001041030028020e000000000084080000000040000000c0000000400a408100000002000000038930080400000040000a102
  | 7, 16 => 0xc4082403853008080000002800000020010a2080000001c0020082001501000000000c0000002312601000000000100080209855008080001081640412010000000800420404000108180084100000000080050041b2060900800000060000000800000010000000280148102ca2004000000000c0000000000000040002c20600304408000508000000006001002000000001c008608060484200000000120000001c000000080012100000822020020440c140110000000007000000000000001c00a00808000e10200192204000000180040080001401050000000200000000000000280000003c2a004000000001c000000000108102
  | 7, 17 => 0xc2a904020002840800a0081000061030008020000000010000000280000009c2a00402000000200000004e5041200c418a400000000100001080000851050000000c000000071a40100000000040028020c0001840c004008300000009c6908400003004000000004828062000000000b8c10480400a808003802200c6a9040400000010000000300000005000000120020041c0060080800000030010a20400000004000000380041103002902040000000c0000004000411030d100400000284000000000800021000000000a1602880000000020000a1000000000000000014000000280000002c6a804020051040c00000010000a100
  | 7, 18 => 0x288208000000240040082800000060000001390304808000000303806200c8192404000000100000002000401030000000b9021480000a2082e0484200000000000000001000000018000000400000004000000040042880650852000028020e0000001c00010800000e1030000000e000384080042880001001010b01c400000000180000002801401050010020f893008040000000000000040000000c411008000000002000000010000000a00000000000000300000007000000060000001f28649000014410300000012000000140000003800851050000000c000000100082081000c5103c219240200520407102090000000004
  | 7, 19 => 0x21820000514418000000080000005000000080000001c0000003000000040021020200000020000000080000008c6aa0400000000240000002000161030000000a00520408000000380150100609804000041040000050800000a102629884000050040400a2082000c91020021020e0000001800000020000000400210200003104140000000801481020000000a0000000000a408380000006ca082400005004080000003800000040000000d9420080000a0083800000060000000c000000190240100640c920000188209903048000000002324c82010000000200018400004288280140102000242038d210804000000300000007
  | 7, 20 => 0x2822080020040c000000200140102000000040000001400208838000000500208206000000140000003e340a200409004020000001400a8081800000040000001200000014000708000000005c6a9040285210800000000300000005000000080000001c000000000085106000000100000840000000048004010500000010002004000000000e15082000000000e00000014000000200000004ca210401902148040040080801441050000000a0032041c0062081800000090018020e0053040c0000003000000030000000e004344040060081a04802000000000c000000080040080000061020018a20600000010004008080080107
  | 7, 21 => 0xc00000010000000400150103c0192400000000180000003000000010029020e0000000f1062900001501000000000a002044100062880800c51030000c200000000170a601000001610300200202003204080080083801401050000000e0000001800a40808000000700000000003104171020901000801060000000c00214413004290000000006000000080000001c00000020000000400218204000000100042882e14c0200000000100001840c000000200000003000242040030440c0000003600c92000029020e0003840c0000001000000070000420600000008000000380000003000000080042040b2060900b24c5200
  | 7, 22 => 0x6000000180000000e35402020000000c00000018000000100000009c8182400000000000000003e14c0200c2aa0400000000180007081b14c4202000142040021041c000000400000009c0192402000000170064900800000060000000c0051040c00a2082800c11000008020a000000270a0510000000005409004000000000000a00828000000042908400002104000000002001081010000c2060000001a188410000140105c2192400000000258260100000000060000c2060000002000a28830000000200000002000000200000003001401010000000e000000140000002800851050000000e00410403024210080041102
  | 7, 23 => 0x8000000140000003000000090000000c000000240062880800801000001c2040000001c00860800000a1000000000c00000010000308100000006c690840000000014000000200000004000000000020041f2862900000000060000000a000000132060900000000030028820a0050040800000020000000700000004005244100000003800000050018020e0002840800428800010c103000042020a00880000000020000000300000008c93208000084083904402020000000000000010006408080002101002102060003840c008008000000003c6814400000000140064080800841030000000a0052040400a008280085106
  | 7, 24 => 0xa0000001800000020000000500192204002004140000001000000050020020a0000002000a8081800000030001c206003104140000004000401050028820b853008000003081800000050028020c00000018000000420480200c01924000a0088000000002e40c92010000000a003244041c01100640c12000001420200000010008608000000001c018a40000304408348010000000009001022060002840400a40810008110400000006000000180001081800000040001420000540400000000380000004ca0824000000000c00000020000000300190206004204072820900001441050000000800000018000000080000005
  | 7, 25 => 0x290202000000140000000800000020000000e0003840800000020014810142908402000000188220100028062000028020e00008400000000183802200ca10a400000000100000003635482020000000c0000001c00000038000e1010000c200000000140000003800000050000000e001004140060083620c12000000c20000520408000708080140101c8082404000000180005081800c4101000802060000001b2042900000000090029020e000000240000002e34412000000c20600000010000000380104104000000100000000c00a0083800000040010020e000000180040882000000040010a2000000001c000000200000000
  | 7, 26 => 0xc40824020010041000a408380016103c40824000000000c00400800000000600014205800188000000002800000030000000e003044000000001801001000700c4000000001b0a80100614c0200ca0824000050041f024210000000000842084000000001000a008280000009c01924000021441000000008004110100000006000000180003081800000070000000200000010000708180000001000000020000001c006088180000008000000060001840c000108080085104c81824000000000c00800800000000100000009881048019262900000c51030018820b85520804008408180085106000000000000001c000000200000006
  | 7, 27 => 0x100000002400a4883000000080000000b943248000000002000000050010a2068120080400a008280000004000000000052041f20409000014010600000012000000200000004000000030000000a0054040c004208180000001c690040000000020000000300000007c810a4000020040c00000008000e10100000008005004140000002800c9100c60824018554080000000030014010500000008005204040007080800000050010020600000014000b08000000005c2a80402000000270064900000000060000000c0000000c0000001800c51000d100400002144040000002000000010b0144000000001000a208280006100
  | 7, 28 => 0x40000004800000080000000a00000024000000200000006000000120000001000208800010810700210206000000100020883000c510300108206005104150820900640c9200ca18a4000003840f1020900000000010002c20000000008004088200002103001002058d21080300649000014810100014202000000140000002000c410000000008000000140080080801091010000000800510410000508080000002629884000003840c00000048000000100014201903048000040082e34852000000000c0000001000428810580e2000000000c00000024000b081b04c0200001822040001840c00a008380085105
  | 7, 29 => 0xc40824000000000f1062900000c8103000000060040040000000028000000100000008000000158a6210063508202c29004000000000f1820900000000040028820b85300804000000080000000c2a00401815408032060900e3484201429084000000001b00649008000000600000008002044000000001801001030d18a4000031440800a0080800851010010020c0003840000a2082e24c02000028020e0010440c00a0080800000050018a2000000001502401000000000900014206000000030062900000801070000000c0000001000000030008510060100400c53108000005081800000040000000c0000001000a408380140102
  | 7, 30 => 0x2088040000000010006488000012101000000080001840d826010080140102000000018502880000a0080800000030000000c0000001400a2082800000020000000e003104030042900600c520000000006000000180000003800000020000000e000000180084081800000000000000c0040040310209000000e103001822020000001c00000030000e1030000000e000084002c01100000000060010a2060054040f1020900324c52000000000c0020040c0000000000000040000000ac93208000000002800851040000000c0001840b1a051000000000600080208000000100086081800411070000000c00000013086490000144105
  | 7, 31 => 0xc000508000000005409004000001840c000000280000008002a020600500404006088180040105ca0824000001840c000000400000007002a02060021441400a4882000000000000000c0000002000a2082314c42000000000000000004000000180000006000000040000001000a2082000401000000000e0000001000000028000000600000002160188000042881000000090000000e00204410000000480041101002002040050041f0a60100000000060000000c0054040c0060880e04842000000000e0030440700649000000000700000013850088000000003001441050002c20600510414006088080000006
  | 7, 32 => 0xc0000001400a008280085104000802000000001c000000180000006000000080032440c0000000000000050000000a0000002400a20820000000100000008000000140000003640c120000290204002144180000001800000060000000e0030041c0000002800000000000000f0c4008000062881800000060010020a0000001c000000280000005c2192400005104140000004801001060028020a0030040c006488080000004000822040052041c002008180000005002002060000001c0000001800c91000029020e0050041400000038000000507014400c53108000040080800401040000000800000010000000300000007
  | 7, 33 => 0x80000000400648808000a100000000084110080400a2082801401060000000e0000001000000010000000600192202002004080064880600c9200c810a4000032041c0000002000021000000000a000000158a621000000000405004400000000180000002000000050008220f8810480400010800001610300000008002044100000002800c81070008220c005204070062900000021000008220600214404000000200000009002002060000001c00a0082b24c82000000000e0000001c006408000000007000000060000001c00000020010c1030010a2040000001000a008300100101000000060000000c000b0800000e100
  | 7, 34 => 0x10000000100000003800000040000000388104803006490000000003c6082400004004140007080000801070029020f901048040001081800061000008220e005104158a62100800061000000000cc13008000060082800000060028020a005004141403100614c02000000000c0e008803284290000006103000042060052041f1a42100000000040d2a04000020040c0064880000000060002420400000020000000200000004002902038d51080310609000000a1000000c204000000180000003868c52000000000e00000017086490000148102000822000050041800a0082800000060000000c0000001c004008000145106
  | 7, 35 => 0xa0001840000000038000000600000009843248002c091000000000800190200001044180060080801441050000000c0050041800a0082e34022000018a2060000002000a2082000000080000c2020000000c00a0083800000050000000a0042040000000020010810100182206000000080042080038062000000000e0001840000a00828000610300000006002044000000003000000060000000a000000140062082e24c0200c81824000000001800000030000e1000000000800000010000000400000003c69084000031440c00000020014810300004200000000118a209000000000100000008c932080000a008280000003
  | 7, 36 => 0xc6a804020000001c00860808014810200000010005004140000003800000050028820a0000001b0864900800000050010020e00000010000508000150100000000000002840400a2082624c02000001c20000000018008408000041103649904000032440c00420800000000840900400000000110a42100000000000000000a1a200800006008180002100c810a4040001840c0000004a04802000000000c00000017204090000041100001022080030041c0000003800811040000000e000000240000001000000090000000904400800000000280144105000000098d2108000086081000000040000000a0000002400a008100000008
  | 7, 37 => 0xc0000001f1a4210000000004c6900400002044132820900614802000000c206000000100000002000000050000000a005404000000001801481010000000c0000001c00a0083800000090010020e1a3148000000003000000030000c20200500414000000180000007000000061a2008000007080000000040000000cc93208040000002800851060028020c000000140040082801401070000000c003144080000003630412010000c2000054040c0c0110000140101000000018121080000000028000000500000006000000008220100000000070000000e0000001310209000000a1000000000c00214418000108180000003
  | 7, 38 => 0x2002060020041400000020000000600000001893008040042882001441040028820a0000002400000028000e1000018020e002044070a011000014410462882401855208040020881800000060000000a000084000000002000000060029020e00320400000000263550200649904000032440c0001080000000010000000a002044131aa8100000000060000000b8d5208070064900800c0105000042060000001400000026500e2000000000a000000110a4210000000006000000000000001c00000040008510400000008000000200000002000000040000000e000000180020883801401060000000ec01048000020081e2041200
  | 7, 39 => 0x802000000001308649000000a1000000c201800388000007081800000040000000e0000000c0064881800000050000000c0000001c0000000000000060000000a000000018260100000000060000000800000020000000180000006c2aa0400000000171a20100214842000010a20c0e028800000308180000004001002000000001c002088000148107000000080002840000a00828000a101001822000000001102401000000a1000000000a000000180000002800000070000c2000000001400a808180148107000000080000001f1a011006348420000000000000000140000001800021000000000800000010000000200000004
  | 7, 40 => 0xc090840085210800000000200150100002882080000000c00000028014410400000008005204080000003800c51030000000600214418004208180100105c29804000000001400000030000000300004200c13008030064900000841070008020600000010000000380000008001902000000001000a0082800000070000000c0003840000000030000000600000008000000031020900000801050000000a000000100000002000c51000010020e005004040000003000000060010a2020000001000000030000000700000000812008000064081800401010000000600038400000000300000006000000098c104800000000180140106
  | 7, 41 => 0x1c200c5310804000508000000007c018a400001044180000000800851030000000800000018000000000104101429084020002840c000708000000003030044000050041c00000020000210162882400000484070064900624c02000000000e000000180000004614c020000000006000084000000002800000040000000ec531080000000030000000400014200000000180007080000851000010020e000000100000000800000050028020c0054040c000000200040104000000080000001c2c09100000c4100000000080000001834a8100650c12000000000a0003840f0a01100000c0107000000000000840f100310000000001
  | 7, 42 => 0xc0021041f1a421000000000600000009941048000000003000000050000000c0000001000a4883000000040000000e000000100003081800841010010a20c411008000000002800c0100000000080032040c00000000000000600000000000000100003080000000030029020e002104030aa01008000000500000008002004000000003000000050028020e0000001800000030000000700000008000000140000003801001050000000e0000000c0000001800c0105030044018530080000a20820000000400000010000000180003080904402000000000a0000001000a4083800021030000000800018400000000200000008
  | 7, 43 => 0x70008020a000000171a421000015010000282208003204000000002800000050028820a000084000060881800c0103000000000052441800000000000000700000008000000100000002800411070000000c0002840c0040083000000070000000a0000000c00000000008410300000008003244031020900000000040001c2000000001000a0081000000070000000a0000001000000038000000700100206000000100000002b04c0200
  | 8, 0 => 0x2082040000001400a208000000005000000040000000800200800000000400188200000000180000002000000020000000800500408000b08000085102000000060000001c0000000800000050000000a005204000064880800000060010a2000000001000840800000000100000002000000180042080000000000000000c0000000800000040000000200000000002004040000000800000040000000800000014006288000000000000000040052040400000010000a100000000020032440000000028000000600014204000000140000002000c51000000000e000384040000001000061000000c20200000004008008000000000
  | 8, 1 => 0x2002000000000800a80800008010100000002000000140000003800c4100000000060000001c00000048000000600000008003144040000002800000060000000600520400002088000000006001822040053040000050800000a1010000000a000000100064880000c11000000000400000020000000200000003002a0200000000040000004800000050000000a0000000400600800000000400100200000000180086080000000080000000e000484000000002800061000000000200000000006288000000004000000080000840000000038000e10100100200000000040000003800c81000000000800400400008208100000004
  | 8, 2 => 0x100000001000000010014410000000002000000080000000800801000000420400000014000000300000007000000020050040000090800000210200000004000084080000002000000040000000c00000018006288000006100001902040000001c006488000000004000000020000001000000020000000600188202000000100000002000c510000000004000000140000000800000070000000c0000001c00000010014010000000000000000140000002800000050000000200500404004288080081102000000080003840000000010000000400102200001044040020880000161000000000e00000000000108000000004
  | 8, 3 => 0x2a02000000001c000000180000001002102020000000400000010000e10200208200005104000005080000000010000000a000000080000002000000010010820200324400000000000000005002802000000000c0000003800000040000000400000018000000380000006002082000000001c000000280000004000802040000001c0062880800c01000000000a000000180000001000061010000000e0002840800a4080000801010000000a0003840000608808000610000200202003104000000002001081000000000a0002840000208800000000500108200000000100000002801481000000000a0000001c000000200000001
  | 8, 4 => 0x200058400000308000000005000000080000001c0000002000000000000000e0031040400000038000e1020000000e0000001c000108000000006000000020000001400820800000000100000008003204000000003000000050000000c0000000400000020004010000004204004004000000002000000070000000e00008400006008100085100000000020032440400000028000000300180200000000080000001800000010000000a0000000c0062880000061000018a202000000040000003000000050008220000000008000b080000000020000000e000000080000003000000050000000a00000018008408100000002
  | 8, 5 => 0xa0000000800000020000000100000008003004040007080000000050000000e001044040000004800061010019220200410400000108000000007000000000000001c0000003000000050000000e00028400000000280108102000000080000840400010800008410200000008000000140040080000000070000000e00000018008408000000007000000080000001c0000002800000030000000c0000001800000038000000400298200002004000005080000c11000000000e0000001000090800000e1000000000e0000001800000040000000100000002000000100001080000c91000000c20400000018000000380000005
  | 8, 6 => 0x14200000000140000003000000060000000e0030440800a4080800000030001c2000000001c0084080000000030020820000314400004208000000000000242020000001c00000020000e1010000000800000014000708000041100001922000000001800000020000000100102204000000240020080000000030000000e0000840000000030000000700000000003204000000001000000060000000e00204400000000100006100000000080054040000000018000e1000000000e00000018000000200000005002182040000001c00000028014c10000014202000000180009081000000010020020000500408000000080000006
  | 8, 7 => 0x20000000c00000028000000200014202000000180000003800000060000000000104400000000300000006000822020000000400a6080000811010000000e000284000000002800c010000188202000000040000003800000000000c20000000008000000180000006001002040002840000090810000210000100200004304000000003801501000001c2000000000800000028000e1000000000e0000001000a208000000008000042000010040000000030000000100190200000284000000003800000050018a202000000140020880800000050000000e0000001c0000003800000040000000e00000010000000280000001
  | 8, 8 => 0xc0000001400010808000000500000002000000080000003800c5102000000080000001c0005080000c8101000000040053040000200808010010100014200000000180000003800000030000000400000010006288000080100000000080043040000608800000000600280202000000080042880800021020000000c0005840000840800000000400000000000000140000002000841000000000a000084000080080800000040000000c0003840000000030000e100000000080040040000640800000000000014202000000100000003000000050010a200000000100000002800061000010020000400404000000200000001
  | 8, 9 => 0x60000001000a4080800000020000000a0000000800a6080000c510000000008000000140001080800000030000000e000384040000003800811000000000a00028400000000280000006000042000000000c00000000010810000000008003204000000003800000040000000c0000000000000038000000500208200003244040042880000c110100182200000000140000000800000060001420200000008000000100084100000000020003840000a8080000c010200000006000384000000003800000060000c204000000140000002800000050000c204000000100000002800c11000000000e0000001c000308000000007
  | 8, 10 => 0x142020021440000000038000e1010000000c0000000c0000003800c1100001802000000001c00000028000000500004200003244000000003800000000000000e0000000c000000280000001001082020000001400000028000e101000000080000001000860808000000500014202001004000005080000000010001c2000000001000000018000000700000004003104000000004000000070000000a0020040000860800000000500000004004004000000002000061010000000a00000010000000280085100000000000000840400608800015010000082200000000000007080000c81010000000800028400000000080000004
  | 8, 11 => 0xe003104000000003800411000000c200000000040000001800000090000000c000000140000003800000030000000800100408000b080000000050001c2020000001400000020000000500014200000000180007080000000050018a20400000018000000180000008002802020021440400000020001610000180200000084000000002800c51000000c20200000004000308000104100000000060000001c008008000000009000000020000001400860800000e1000000000a0000001800000038010c101000142000000001c0000003800121020000000e0041040400a4080800801000000000200018400000000300000007
  | 8, 12 => 0x60032040400000010000a1000000000c00300400000000000000003000822000000001800a80800000610000000008003044000000003001001000000000c0000000c00000038008110000000006000284000001080000021020000000600000018000000100000007001882000000001c00000000000000600000008000000200040880000000040000000c004204080000003800000070000000e0000001000400808000000400210200000000140042080000000050000000c000000140000003000c110100180200000000100042880000c51000000000c0000001c0003080000000030002c20000000008008208100000004
  | 8, 13 => 0xe000584000000003800000080000000400008400006008080000007002902000000001400a4080800000060000c2020000001c0001080000000010019220000038404006088000000005000000080020040000200800000000600188202000000140000001000811000000000c0000001000000028010010000000006000000180000001800000020000c2000000001800000028000000400080200000284040000002800000050002c2000000000400000038000000500210204000000140062880800000010000000e000000140064880000000050010a200000000100000002800000050000000a00000010000000180000006
  | 8, 14 => 0x1902000000001000200800000000400000008000000180000002001081000001c200000584000000001800000030000000c002104000003080000c91010000000c0000001c00428800000a1010000000c001044000086081000121020000000a004204000000001000000050000000e0000000800000028000000000000004005404000000002000c51000000c20000028400000000200000007001802000000001c0001080000000030000000a0003840400000020000a1000000000a001004000000002800811000000000c0000840000000018000000600004200000000040064080000000070000000e00000010000000200000000
  | 8, 15 => 0x80001840000400800000000500080202000000100000002800000050000000c0000001000000020008110000014200000000180000003800000050000000a004004000020880800000060000000800038400000000300000005000042000021040000a8080000000040001c200000000180000001800000070000000c0001840000a8080000000030000000e000000140005080000061000000000e002044040000003000000000000000c0000001c000000200000003002a0200000000100000002000851010000000c0000001c0000002800000050000000c000000000001080000000050000420000000004006208000000001
  | 8, 16 => 0x14200000000100000003000000050000000e0001840400628800000000600082200000000040000003800841000000c20000038400000000280000000002a0200000000140001080000c1100001902000000001800408800000000300004202000184000000000000000060000000c00000010000000000000003000142000000002000000020000000400000008000000140000003000000050000000400028400000000300000005002002020001840000000020000e1000000000e002104000000002800000060000000a000000100040080000851000000000400320400000000300000007000000080000001c006488000000004
  | 8, 17 => 0x18020000000010000000280150100000000060000001400648800000000700000008002044000000003000000050010a2000000840000070800000000500000000000000000000000800000040000000c000284000000002800000040000000c0000001c00000028000000700004200000000040000001800c41000000000c000000140040080000c510000000008003044000003080000000040000001000038400000000280000007000000000000001c0007080001501000000000c0000001400000030000000400080200000000180000002000841010000000c00314400000308080000005000042000000001c000000280000004
  | 8, 18 => 0x600000018000000380000004
  | 9, 0 => 0x40000000000000000000000000000004000000000000000000000000000000400000000000000000000000000000080000000000000010000000400000000000000000000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 31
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
  | 2 => 2
  | 3 => 2
  | 4 => 14
  | 5 => 108
  | 6 => 431
  | 7 => 816
  | 8 => 380
  | 9 => 28
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 45
  | 6 => 1052
  | 7 => 2797
  | 8 => 1156
  | 9 => 21
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 9), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 8), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 8), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 8), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 7), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 7), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 7), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 7), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction20.dom, Restriction20.roots, Restriction20.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 471, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffff000000000000ffff0000, 16)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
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
private theorem tagChecked_456 : ∀ i, 456 ≤ i → i < 468 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_468 : ∀ i, 468 ≤ i → i < 471 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 3 468 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 471 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 tagChecked_72) (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)))) (range_split (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168))) (range_split (range_split tagChecked_180 tagChecked_192) (range_split tagChecked_204 (range_split tagChecked_216 tagChecked_228))))) (range_split (range_split (range_split (range_split tagChecked_240 tagChecked_252) (range_split tagChecked_264 (range_split tagChecked_276 tagChecked_288))) (range_split (range_split tagChecked_300 tagChecked_312) (range_split tagChecked_324 (range_split tagChecked_336 tagChecked_348)))) (range_split (range_split (range_split tagChecked_360 tagChecked_372) (range_split tagChecked_384 (range_split tagChecked_396 tagChecked_408))) (range_split (range_split tagChecked_420 tagChecked_432) (range_split tagChecked_444 (range_split tagChecked_456 tagChecked_468))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 2 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 2 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → dat.check 4 i = true := (range_split z4_0 z4_12)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 108 → dat.check 5 i = true := (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96))))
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
private theorem z6_420 : ∀ i, 420 ≤ i → i < 431 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 420 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 431 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 (range_split z6_84 z6_96)))) (range_split (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)) (range_split (range_split z6_156 z6_168) (range_split z6_180 (range_split z6_192 z6_204))))) (range_split (range_split (range_split (range_split z6_216 z6_228) (range_split z6_240 z6_252)) (range_split (range_split z6_264 z6_276) (range_split z6_288 (range_split z6_300 z6_312)))) (range_split (range_split (range_split z6_324 z6_336) (range_split z6_348 z6_360)) (range_split (range_split z6_372 z6_384) (range_split z6_396 (range_split z6_408 z6_420))))))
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
private theorem z7_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_744 : ∀ i, 744 ≤ i → i < 756 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_756 : ∀ i, 756 ≤ i → i < 768 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 756 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 780 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_780 : ∀ i, 780 ≤ i → i < 792 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 780 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_792 : ∀ i, 792 ≤ i → i < 804 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_804 : ∀ i, 804 ≤ i → i < 816 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 804 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 816 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 z7_84))) (range_split (range_split (range_split z7_96 z7_108) (range_split z7_120 z7_132)) (range_split (range_split z7_144 z7_156) (range_split z7_168 (range_split z7_180 z7_192))))) (range_split (range_split (range_split (range_split z7_204 z7_216) (range_split z7_228 z7_240)) (range_split (range_split z7_252 z7_264) (range_split z7_276 z7_288))) (range_split (range_split (range_split z7_300 z7_312) (range_split z7_324 z7_336)) (range_split (range_split z7_348 z7_360) (range_split z7_372 (range_split z7_384 z7_396)))))) (range_split (range_split (range_split (range_split (range_split z7_408 z7_420) (range_split z7_432 z7_444)) (range_split (range_split z7_456 z7_468) (range_split z7_480 z7_492))) (range_split (range_split (range_split z7_504 z7_516) (range_split z7_528 z7_540)) (range_split (range_split z7_552 z7_564) (range_split z7_576 (range_split z7_588 z7_600))))) (range_split (range_split (range_split (range_split z7_612 z7_624) (range_split z7_636 z7_648)) (range_split (range_split z7_660 z7_672) (range_split z7_684 z7_696))) (range_split (range_split (range_split z7_708 z7_720) (range_split z7_732 z7_744)) (range_split (range_split z7_756 z7_768) (range_split z7_780 (range_split z7_792 z7_804)))))))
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
private theorem z8_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_372 : ∀ i, 372 ≤ i → i < 380 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 8 372 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 380 → dat.check 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 z8_36)) (range_split (range_split z8_48 z8_60) (range_split z8_72 z8_84))) (range_split (range_split (range_split z8_96 z8_108) (range_split z8_120 z8_132)) (range_split (range_split z8_144 z8_156) (range_split z8_168 z8_180)))) (range_split (range_split (range_split (range_split z8_192 z8_204) (range_split z8_216 z8_228)) (range_split (range_split z8_240 z8_252) (range_split z8_264 z8_276))) (range_split (range_split (range_split z8_288 z8_300) (range_split z8_312 z8_324)) (range_split (range_split z8_336 z8_348) (range_split z8_360 z8_372)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_24 : ∀ i, 24 ≤ i → i < 28 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 4 24 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → dat.check 9 i = true := (range_split z9_0 (range_split z9_12 z9_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true :=
  span_ok (by decide +kernel : span (dat.check 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true := z10_0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, dat.check s i = true := by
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
def target (x : Fin 7 → Bool) : Bool := (317524101396768837100521028691163146944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 8]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115191

theorem PEqualNP.Outside.L_meta_115191 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317524101396768837100521028691163146944 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317524101396768837100521028691163146944 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 317524101396768837100521028691163146944 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (317524101396768837100521028691163146944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115191.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 8]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
