import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115228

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
def dom : Nat := 0xffff0000
def goal : Nat := 0xeaa80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def pairs : List (Nat × Nat) := [
  (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30),
  (16, 19), (16, 21), (16, 23), (16, 25), (16, 27), (16, 29), (16, 30), (17, 31), (18, 31), (20, 31), (22, 31), (24, 31),
  (26, 31), (28, 31), (16, 31)]
def dictW : Nat → Nat
  | 0 => 0xaaaa0000aa000000a0a000008888000055550000333300000f0f000000ff0000
  | 1 => 0xee000000ecec0000e0e00000cccc0000cc880000cc000000c8c80000c0c00000
  | 2 => 0xfaf00000fa000000f8f80000f0f00000f0a00000f0000000eeee0000eecc0000
  | 3 => 0xfff00000ffcc0000ffaa0000ffa00000ff880000ff000000fcfc0000fafa0000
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
  | 3, 0 => 0xe51874f51474d52074fc9874b51874d51274d51c74d65074d55874ed1864d61854d52244d51874d4d874d5d874d51674dd1874a3d874d35874
  | 4, 0 => 0x1fd5187506a8c1a775461d41a61c29aa30e35d668c3afb5461d75461c4baa31075d518702ea8c38541461c080d51874d51872aea8c51d75461c8baa30e65d522c3aea9261d758a30ea0d50e24
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xfac2ee88e6640e47d643a6cfd3fa974ec930919ec81a2ef5b634c18a99cb01d47d36632a77a788336e0041ec68609e7b655b8e7733c4be18280954741dcec7a31ad499cd178d5a85114f6c84
  | 4, 0 => 0xea73e768cab225e5c5ba0bbebf6e0d42bf212987af962590ae938ec0a6041c4d9d68f94d8932f07e6b68a146661ef43b655b8e77630ad634621e04cf3d5cbb652ecc0ad126ac6fbd1df0cea410ba91d5042621bf
  | 5, 0 => 0x655b8e77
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
end Restriction0
namespace Restriction1
def dom : Nat := 0xf000f000
def goal : Nat := 0xe0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 15), (13, 29), (14, 15), (14, 30), (28, 29), (28, 30), (12, 15), (12, 29), (12, 30), (13, 31), (14, 31), (28, 31),
  (12, 31)]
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
def dom : Nat := 0xf0f0f0f0
def goal : Nat := 0xe0a08080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4026593280, 22, 30)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xff00ff00
def goal : Nat := 0xea008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xffffffff
def goal : Nat := 0xeaa88888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (5, 21), (6, 7), (9, 11), (9, 25), (10, 11), (13, 15), (13, 29), (14, 15), (14, 30),
  (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30),
  (0, 3), (0, 7), (0, 11), (0, 15), (0, 19), (0, 21), (0, 23), (0, 25), (0, 27), (0, 29), (0, 30), (1, 31),
  (2, 31), (5, 31), (6, 31), (9, 31), (10, 31), (13, 31), (14, 31), (17, 31), (18, 31), (20, 31), (22, 31), (24, 31),
  (26, 31), (28, 31), (0, 31)]
def dictW : Nat → Nat
  | 0 => 0x3f3f3f3f333333333030303022222222111111110fff0fff0f0f0f0f00ff00ff
  | 1 => 0x7777777777770000707070705f5f5f5f5f005f00555555555500550044444444
  | 2 => 0xc000c000bbbbbbbbaaaaaaaaaa00aa00a0a0a0a0a000a0008888888880808080
  | 3 => 0xea00ea00e0e0e0e0e0e00000ddddddddcccccccccc00cc00c888c888c0c0c0c0
  | 4 => 0xeeeeeeeeeeee0000eecceecceeaaeeaaeeaa0000ee00ee00ee000000eaeaeaea
  | 5 => 0xff00ff00fcccfcccfaf00000faaafaaafaaa0000f8f8f8f8f0f0f0f0f000f000
  | 6 => 0xffff0000ffa0ffa0ff88ff88
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xd400fff9200017e7fffcffc3fecccfff9c7871c787fff07f01f
  | 1 => 0xf777ffff3e7dfaaabfff25cdb511100060818600aa80000736d
  | 2 => 0x70b0001f019c1fd55ffffe3249c280007c06401555000368c92
  | 3 => 0xffffffffffffefe00003ffc00133300063878e7fddffffffcf3
  | 4 => 0x440000006180080000000c000000000000000000000000000
  | 5 => 0x80000001801aaabfff25cdb40554000039b68028000000360
  | 6 => 0x2aaa0006d19244140000c032000200000006000444000060c10
  | 7 => 0xd0000001ec01198000183c702000000300007f557ffff8c92
  | 8 => 0x210000060e00041e0000c03f8080000018000004ee800067f7d
  | 9 => 0x2bff0006dfffe5600000dbc000abe8001b47f910fa800307fed
  | 10 => 0x410000180e00099980031c3c7133300063878e2060000c00f00
  | 11 => 0x70f0001f01fc0d5d4003da3e4930000063800020ea800c07f6d
  | 12 => 0xfe00003ffc001c3d0007c07f63878000f80fe0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x7dc6fc3fc0000ca8c6871800007303b01f
  | 1 => 0x76ab3e5d60000a8125892000011020910400002a0496248
  | 2 => 0xb097891c000010029020000002005204000000400a40800
  | 3 => 0xd41dad4900001a83b5a9200003107295040000595bcd8e3
  | 4 => 0xffff4d4864e39fffe821001c03fffcaf894adbffff84a020514
  | 5 => 0xffff811481a01fffeffd6fdffffffdffadfbffffffb8c5847e0
  | 6 => 0xffffabf6d3b6fffff432d03683fffeafdb4edbffffc4aa60d14
  | 7 => 0xfffff19f89fc1ffff9ab9cbc73ffff307395047fffd5fb69db7
  | 8 => 0xfffffe1fff491ffffe33f13f83ffffc07e25207ffffffffffff
  | 9 => 0xffffffffffffffffffc3ffe923ffffefff6ffbfffffffffffff
  | 10 => 0xfffffe1fff491ffffdffdefeffffff3573978e7fffe08e40f00
  | 11 => 0xfffff19f89fc1ffffd7fda7edffffff07fb5247ffffffffffff
  | 12 => 0x1fffffc3ffe923fffff77fb7fe7ffffdffedff7
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x217513
  | 3, 0 => 0xca27914be98d1485d6d54be67514a668914bea9914
  | 4, 0 => 0x2fa679915cb0a9b5572be96555ca279b556fa636d55ca97db556fae96d55ca9895456f99d6d55cafa644572be06d35be9995456fa5b54e5bed6d55172a656955ca96d52d72bec6d35a6689b556fa666d15ca99e24572bdb54d5cafaa74540be99914
  | 5, 0 => 0x2fa666d55032be99d15cafa5b54f6cafa5c6d56cafa5b5d56be99e66d56cafba96d56cafa5a55160326d50405ca9a1b5546cafb296d56032bd51815cafa5b5486cafa5b5526cafa5b5456caf9de6d56cafa5b5446cafa5b5436cafa5e6d56cb0a5b5516cafa646d56cafa5b54c6caf6d85536032be92865cafa675516032a626d55032bdb2815cafa5b5506cb1a5b5536cafa5b5496cafa5b5476cafa5b5956
  | 5, 1 => 0xcafa5b5426cafa676d16cafa656d56
  | 6, 0 => 0xcafa686d56032be96ca5cafa676d56cafa5b5516cafa5b5546cafa5b5466cafa5b6956032be95465cafa5b54a6032bdb5415
  | 7, 0 => 0x32be96d55
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xc41f26ce
  | 3, 0 => 0xdcc6f14dda9e0fcfa14b17888bebb265460bcb07320b3e79
  | 4, 0 => 0xdce95fecdc186393bdf4ca3bb9f2e207b7ca0089b6672921ae8a890598fbaec56917a31f658f80535c5f583a5bf8865957a10e3b49b9a63b462ddd5932555b962c584c372337bbc11dff656f19ec88580fd8cbe305ebfbca02f08751
  | 5, 0 => 0xf714ac5ef1e022c0e162395ae01c780bd6d144a2d31106d0c7d5d29cbe446415ba1550a6b8ae7006b17c5fcea8098e0388ac3bab87d7110172d2e45f72c306e06387a1eb5ab87c0c50d076ec4c3654b34b91ef4245cae54e43e898d742bb710d3bf588c037f4ea9b314b5e542fd943aa1d1fa07716c3a8da1435ac541169e8e10b6c1ab6045030ec004e35ef
  | 6, 0 => 0xd934b1dbd7a03fc8b3fd355c70ef492d653d59334ebe596b35a0518033af7b4d30a83ed01927c5d3
  | 7, 0 => 0xda045cc1
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xdc7e971d7f036db56f992c7f11ae0720
  | 4, 0 => 0xda045cc1d6617445c036e0efbe2a27f2be294d4dbdc116d9ae6b824193ed7ea2831669617f53078f752a75c371331d156a53e25962ff87d54e77896748e5b47b1e23ce431d1fa0770f2cacf9040b947e0217d9f5
  | 5, 0 => 0xfeb76279f7be659dda045cc1d324fa44c5a23bf7c0f42ef8bc1d7674b20589afa3e2e662a374d91b9b553e079a435555939fe08b92999cee91048263895b30e888bf1f0d8639b92083882b037c2cf4f46ba476276a39336f69369c5257df1b644ebe596b4df696344b1c70b847d3aadd45ed71f844ed67a644a797934244a63a33c9f7d130a83ed02d69530e2d31ba182bc5a6722879e54620aeda4820873b7c1ef2c9691aacea971772fd64167fbdbe164b360512a79e871211c797111e289310b6c8540daf8bd70d6b07280c564dc7091f13e908f32cba012fcea40050b9c5
  | 6, 0 => 0xda045cc1d6c22f50ce736063bfaacddfa89f632995c4641685fef0c57be2574f767e4f0a4a37c7d645c7b9da44a797932156e66205708dd2
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x20880401042048061840900c3081202
  | 4, 0 => 0x1082040000000610209001044020020880400000000061a2010000000001001082020000000800000000000000284082400000000040040880904402008608240000000000000000080081101
  | 5, 0 => 0x10040000000000000000000000004000000000000000000401000000c20000300400002088000000001000000040032040000208800000a100000000040000000800400800000000000000000000000040000000800401000000c200001004000000001000021000001c200000000080000001000c010000004200000084000000001000000020000c200000000080000001000c8100000042000001840000420800000000000000002003104000042080000000010000c200000084000000001000401000000000200000008000000080000000
  | 6, 0 => 0x2000000000000000000000010000000000000000000000000000000000000000000000200000008000000000000000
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
  ⟨dom, goal, roots, pairs, 51, 6, 32, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf000f000f000f000f000f000f000f0, 4)]], false⟩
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
end Restriction4
namespace Restriction5
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xeaaa000000000000eaa80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(79226953588444722964369244160, 17, 81)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeaaa0000eaa80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xf000f000f000f000
def goal : Nat := 0xe000c000e0008000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17294086451893370880, 14, 46)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0a0c080e0a08080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17294086455919964160, 22, 30)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00c800ea008800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xf0f0f0f000000000
def goal : Nat := 0xe0a0c08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (37, 39), (37, 53), (38, 39), (38, 46), (44, 46), (45, 47), (45, 61), (52, 53), (54, 55), (54, 62), (60, 61), (60, 62),
  (36, 39), (36, 46), (36, 47), (36, 53), (36, 55), (36, 61), (36, 62), (37, 63), (38, 63), (44, 63), (45, 63), (52, 63),
  (54, 63), (60, 63), (36, 63)]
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
end Restriction10
namespace Restriction11
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeaaac88800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(17361641477096079360, 42, 46)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeaaac888eaa88888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (5, 21), (6, 7), (9, 11), (9, 25), (10, 11), (13, 15), (13, 29), (14, 15), (14, 30),
  (14, 46), (17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30),
  (28, 29), (28, 30), (33, 35), (33, 49), (34, 35), (37, 39), (37, 53), (38, 39), (38, 46), (41, 43), (41, 57), (42, 43),
  (42, 46), (44, 46), (45, 47), (45, 61), (48, 49), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (0, 3), (0, 7), (0, 11), (0, 15), (0, 19), (0, 21), (0, 23), (0, 25), (0, 27), (0, 29),
  (0, 30), (0, 35), (0, 39), (0, 43), (0, 46), (0, 47), (0, 49), (0, 51), (0, 53), (0, 55), (0, 57), (0, 59),
  (0, 61), (0, 62), (1, 63), (2, 63), (5, 63), (6, 63), (9, 63), (10, 63), (13, 63), (14, 63), (17, 63), (18, 63),
  (20, 63), (22, 63), (24, 63), (26, 63), (28, 63), (33, 63), (34, 63), (37, 63), (38, 63), (41, 63), (42, 63), (44, 63),
  (45, 63), (48, 63), (50, 63), (52, 63), (54, 63), (56, 63), (58, 63), (60, 63), (0, 63)]
def dictW : Nat → Nat
  | 0 => 0x555555005555550033ffff0033ffff000fffff000fffff0000ffff0000ffff00000000777777770000000055ff55ff000000003333ffff0000000000ffffff
  | 1 => 0x3ff03ff03ff03ff0333033303330333030333330303333300ffffff00ffffff00ff00ff00ff00ff00f0f0f000f0f0f000cccccc00cccccc0055ffff0055ffff
  | 2 => 0xf0fffff0f0fffff0f0f0f0f0f0f0f0f0ccc0ccc0ccc0ccc0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa05ff05ff05ff05ff05550555055505550505ffff0505ffff
  | 3 => 0x1111111111111111111100001111000010101010101010100fffffff0fffffff0fff0fff0fff0fff0fff00000fff00000ff00ff00ff00ff00f5f0f5f0f5f0f5f
  | 4 => 0x22002200220022001f1f1f1f1f1f1f1f11ff11ff11ff11ff115511551155115511331133113311331111ffff1111ffff11115555111155551111333311113333
  | 5 => 0x323232323232323230f030f030f030f03030303030303030300030003000300022aa22aa22aa22aa2222aaaa2222aaaa22222222222222222222000022220000
  | 6 => 0x3333ffff3333ffff33333333333333333333000033330000333033303330333033223322332233223300ff003300ff0033003300330033003300000033000000
  | 7 => 0x3f3f3f3f3f3f3f3f3f3f00003f3f00003c3c3c3c3c3c3c3c373737373737373733ffffff33ffffff33ff33ff33ff33ff3377337733773377333f333f333f333f
  | 8 => 0x50005000500050004c4c4c4c4c4c4c4c44cccccc44cccccc4444cccc4444cccc4444444444444444444400004444000044004400440044003fff3fff3fff3fff
  | 9 => 0x55505550555055505500ff005500ff0055005500550055005500000055000000545454545454545450f050f050f050f050705070507050705050505050505050
  | 10 => 0x575757575757575755ffffff55ffffff55ff55ff55ff55ff55ff000055ff0000555f555f555f555f5555ffff5555ffff55555555555555555555000055550000
  | 11 => 0x707070707070707066666666666666665fff5fff5fff5fff5f5f5f5f5f5f5f5f5f5f5f5f000000005f00ff005f00ff005f005f005f005f005a5a5a5a5a5a5a5a
  | 12 => 0x77ff000077ff00007777ffff7777ffff7777777777777777777777770000000077770000777700007700ff007700ff00770077007700770070f070f070f070f0
  | 13 => 0x88888888888888888888000088880000888088808880888088008800880088008080808080808080808000008080000080008000800080007f7f7f7f7f7f7f7f
  | 14 => 0xa000a000a000a000a0000000a000000099999999999999998f8f8f8f8f8f8f8f8c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a88ff88ff88ff88ff8888ffff8888ffff
  | 15 => 0xaa000000aa000000a8a8a8a8a8a8a8a8a8a88888a8a88888a888a888a888a888a800a800a800a800a0ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0a00000a0a00000
  | 16 => 0xaaaa8888aaaa8888aaaa0000aaaa0000aaa0aaa0aaa0aaa0aaa00000aaa00000aa88aa88aa88aa88aa888888aa888888aa880000aa880000aa00aa00aa00aa00
  | 17 => 0xafafafafafafafafafaf0000afaf0000af00af00af00af00aaffffffaaffffffaaff00ffaaff00ffaaaaaaaaaaaaaaaaaaaaaaaaaa000000aaaaaaaa88880000
  | 18 => 0xbbbbbbbbbbbbbbbbbbbbaaaabbbbaaaabbbb3333bbbb3333bbbb0000bbbb0000bbaabbaabbaabbaabb33bb33bb33bb33b0b0b0b0b0b0b0b0afffafffafffafff
  | 19 => 0xc0f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0c00000c0c00000c080c080c080c080c000c000c000c000c0000000c0000000bfbfbfbfbfbfbfbfbbbbffffbbbbffff
  | 20 => 0xcc00cc00cc00cc00cc000000cc000000c8c8c8c8c8c8c8c8c8c88888c8c88888c8c80000c8c80000c888c888c888c888c800c800c800c800c0ffc0ffc0ffc0ff
  | 21 => 0xcccccccc88008800cccccccc00000000cccc0000cccc0000ccc0ccc0ccc0ccc0ccc00000ccc00000cc88cc88cc88cc88cc888888cc888888cc880000cc880000
  | 22 => 0xcf00ff00cf00ff00cf00cf00cf00cf00cdddcdddcdddcdddccffffffccffffffccffccffccffccffccff0000ccff0000ccccccccccccccccccccccccc0c00000
  | 23 => 0xdddd0000dddd0000dd55dd55dd55dd55dd00dd00dd00dd00dcdcdcdcdcdcdcdccfffcfffcfffcfffcfcfcfcfcfcfcfcfcfcfcfcf00000000cfcf0f0fcfcf0f0f
  | 24 => 0xe0a0e0a0e0a0e0a0e000e000e000e000df00df00df00df00ddffddffddffddffddddffffddddffffddddddddddddddddddddccccddddccccdddd5555dddd5555
  | 25 => 0xea00ea00ea00ea00ea00c000ea00c000e8e8e8e8e8e8e8e8e8e8c8c8e8e8c8c8e0e0e0e0e0e0e0e0e0e0c0c0e0e0c0c0e0e0a0a0e0e0a0a0e0c0e0c0e0c0e0c0
  | 26 => 0xeaeaeaea00000000eaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaea0000eaea0000eaaaeaaaeaaaeaaaeaaaaaaaeaaaaaaaeaaa0000eaaa0000eaa0eaa0eaa0eaa0
  | 27 => 0xee00cc00ee00cc00ee000000ee000000ececececececececececccccececcccceccceccceccceccceccccccceccccccceca0eca0eca0eca0eaeaeaeaeaeaeaea
  | 28 => 0xeeaaeeaaee000000eeaaeeaa00000000eeaacc00eeaacc00eeaaaaaaeeaaaaaaeeaa0000eeaa0000eea0eea0eea0eea0ee88ee88ee88ee88ee00ee00ee00ee00
  | 29 => 0xeeeaeeeaeeeaeeeaeeea0000eeea0000eee0eee0eee0eee0eecceecceecceecceecccccceecccccceeccaa00eeccaa00eecc0000eecc0000eeaaeeaaeeaaeeaa
  | 30 => 0xeeeecccceeeecccceeeecccccccc0000eeeecccc00000000eeeeaaaaeeeeaaaaeeee8888eeee8888eeee0000eeee0000eeeceeeceeeceeeceeeccccceeeccccc
  | 31 => 0xf0000000f0000000efefefefefefefefefef0000efef0000ef00ef00ef00ef00eeeeeeeeeeeeeeeeeeeeeeeee0e00000eeeeeeee88888888eeeeeeee00000000
  | 32 => 0xf0c0f0c0f0c0f0c0f0c00000f0c00000f0a0f0a0f0a0f0a0f0a0f000f0a0f000f0a0a0a0f0a0a0a0f0a00000f0a00000f030f030f030f030f000f000f000f000
  | 33 => 0xf0ff00fff0ff00fff0f0f0f0f0f0f0f0f0f0f0f0f0000000f0f0f0f0c0c00000f0f00000f0f00000f0e0f0e0f0e0f0e0f0e0f000f0e0f000f0e0e0e0f0e0e0e0
  | 34 => 0xf3f33333f3f33333f3f0f3f0f3f0f3f0f333f333f333f333f3330000f3330000f330f330f330f330f300f300f300f300f1f1f1f1f1f1f1f1f0fff0fff0fff0ff
  | 35 => 0xf8f88888f8f88888f8f0f8f0f8f0f8f0f8a8f8a8f8a8f8a8f888f888f888f888f5f5f5f5f5f5f5f5f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3
  | 36 => 0xfaa0faa0faa0faa0faa0f000faa0f000fa00fa00fa00fa00fa00f000fa00f000fa000000fa000000f8f8f8f8f8f8f8f8f8f8f0f0f8f8f0f0f8f8c8c8f8f8c8c8
  | 37 => 0xfaf0aa00faf0aa00faaafaaafaaafaaafaaafaaafaa00000faaafaaaf0a00000faaafaaa00000000faaaf000faaaf000faaaaaaafaaaaaaafaaa0000faaa0000
  | 38 => 0xfafafafac8c80000fafaf0f0fafaf0f0fafaaaaafafaaaaafafa0000fafa0000faf8faf8faf8faf8faf0faf0faf0faf0faf0fa00faf0fa00faf0f0f0faf0f0f0
  | 39 => 0xfcccccccfcccccccfccc0000fccc0000fca8fca8fca8fca8fc00fc00fc00fc00fc00cc00fc00cc00fafafafafafafafafafafafafaf0f0f0fafafafaf8f8f0f0
  | 40 => 0xfcfcccccfcfcccccfcfc0000fcfc0000fcf8fcf8fcf8fcf8fcf0fcf0fcf0fcf0fcf0cc00fcf0cc00fcecfcecfcecfcecfcccfcccfcccfcccfcccf000fcccf000
  | 41 => 0xfeee0000feee0000feccfeccfeccfeccfeaafeaafeaafeaafeaa0000feaa0000fe00fe00fe00fe00fe00cc00fe00cc00fcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0
  | 42 => 0xff00ff0088008800ff000000ff000000fefefefefefefefefefeccccfefeccccfefeaaaafefeaaaafefe0000fefe0000fef0fef0fef0fef0feeefeeefeeefeee
  | 43 => 0xff80ff80ff80ff80ff55ff55ff55ff55ff33ff33ff33ff33ff330000ff330000ff30ff30ff30ff30ff11ff11ff11ff11ff00ff00ff00ff00ff00ff00a000a000
  | 44 => 0xffaaff00ffaaff00ffaaaaaaffaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff00ff88ff00ff888888ff888888
  | 45 => 0xffccffccffccffccffccff00ffccff00ffccccccffccccccffcc0000ffcc0000ffc8ffc8ffc8ffc8ffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaaffaaf0a00000
  | 46 => 0xfff00000fff00000ffeeffeeffeeffeeffeeff00ffeeff00ffeeeeeeffeeeeeeffeeccccffeeccccffeeaaaaffeeaaaaffee0000ffee0000ffe0ffe0ffe0ffe0
  | 47 => 0xffff000088880000ffff000000000000fffcccccfffcccccfffaf0f0fffaf0f0fffaaaaafffaaaaafff0fff0fff0fff0fff0ff00fff0ff00fff0f0f0fff0f0f0
  | 48 => 0xffffccccffffccccffffcc88ffffcc88ffff8888ffff8888ffff8800ffff8800ffff8080ffff8080ffff1111ffff1111ffff0000ffff0000ffff0000aa000000
  | 49 => 0xffffffff88880000ffffffff88008800ffffffff80808080ffffffff55550000ffffffff33003300ffffffff30303030ffffffff11111111ffffffff00000000
  | 50 => 0xffffffffaaa0aaa0ffffffffaa88aa88ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffffa000a000ffffffff88888888
  | 51 => 0xfffffffff0a00000fffffffff0000000ffffffffee000000ffffffffe0e00000ffffffffcccc0000ffffffffcc880000ffffffffcc000000ffffffffc0c00000
  | 52 => 0xfffffffffff00000ffffffffffcc0000ffffffffff00ff00ffffffffff000000fffffffffcfc0000fffffffffa000000fffffffff0f0f0f0fffffffff0f00000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8000fffffffffe000001ffffffc0007fafffffff000000ffff27e0002affffffff80000064bffff00003ffffffffc0000001fffff
  | 1 => 0x8f6a1d55fffffe0f9cc80f0e4942ff85ffffffff017fff017fffe0ffc1ffffffff807fff807ffff01fe03fffffffc00fffc001fff
  | 2 => 0x8f0f1e1ffffffe0f80fe0ff00f86660ccc0000000738780707c7028a855500000003433203439251ffe3bfffffffc1ffffc1e1fff
  | 3 => 0x9f1f3e3ffffffe1f83fe1ff03fca8a9515ffffff09419b09781b647548aaffffff843ccd843c6db1ffe3ffffffffc1ffffc1fffff
  | 4 => 0x9502aa00000000633600f1b6df97bf2fffffff3fc67f3ff827efca9f157fffff9fe3321fc012567fecbfffffffce3fffce21fff
  | 5 => 0xb3ff67fffffffe71fffe71ffffd999b333ffffff38c78738f838ca8a95150000001b43321b40124002a045400000000066c01e06d
  | 6 => 0xbf3f7e7ffffffe7f8ffe7ff07f9f803f000000003fc0003ff8000f0f1e1e0000001f83fc1f801f97e76fceffffffcff1f9cffe0f3
  | 7 => 0xd540a801ffffff9290019200002a805400000000c94000c900001110220000000060840060800017ffefffffffffcfffffcffffff
  | 8 => 0xd545aa0bffffff92903792f006eaffd4ffffffffc97fffc907fff55aaa557fffffe4a7326483925abab5157ffffff25e66f24036d
  | 9 => 0x9000a00000000063000001b07bb9f733fffffff9cf87f9f838f7d3ef87ffffffe7e43fe7fc03fbe95782bffffff3f21933e0012
  | 10 => 0x9502aa00000000633600f1b6804a815500000000319b0078db402540aa8000000018cd803c6da0000040000000000000001e000
  | 11 => 0x44d58aaa00000182733782f1b6a6664c4c000000c73878c700c711312222000000609c0c60806188181010000000300e003000300
  | 12 => 0x50d5a2aa00000190733790f1b6a87850f0000000c83f80c807f814342828000000641cc064006c0a0014000000003200003200000
  | 13 => 0xd5ffabffffffff92ffff92ffffeaead555ffffffc9799bc978db55402a8000000064a00064bc000a9a9515000000324e66324036c
  | 14 => 0xdfffbfffffffff9fffff9fffffefefdf5fffffffcff9ffcff8dff7f7efafffffffe7fcffe7fc6ffafaf5d5fffffff27e67f27e36f
  | 15 => 0xf7f7eeeffffffff3ff3ff3f1f7bb807700000000f9c000f9f80019b9b33300000078df0e78c071defefdddfffffffe7fe7fe7e3ef
  | 16 => 0x2a2a55540000006d0cc86d0e4915002a00000000368000368000080810500000001803001803901fffffdffffffffffffffffe3ff
  | 17 => 0x40408100000001801001800e0015152aaa0000003686643687248a8a95550000001b43321b439245454aaa8000000da1990da1c92
  | 18 => 0x6e6add54000001ef1cc9ef0e4926264c8c000000c70878c707071313264600000063843c6383838989132200000031c21831c1c10
  | 19 => 0x7c68f950000001fe1cc1fe0e48387870f0000000f83f80f807f81c1838500000007c07007c03900e001c000000003e00003e00000
  | 20 => 0xff6bff57ffffffff9ccffffe49fffffeffffffffffffffff87ffffdabf557fffffffe7327fc3924fe01f800000003ff0003fe0000
  | 21 => 0xff7bff77ffffffff9fcffffe79ffffffffffffffffffffffffffffdbffd7ffffffffe73fffff93efe01fc00000003ff0003ffe000
  | 22 => 0x7f7b0000000001ff9fce000000387870f0000000f83f80f807f81c1c38580000007c07c07c039c098b336640000031c278f1dfc71
  | 23 => 0x4ccc99980000018e70f18e0f8e155fabff00000036b7ff36ffffffdfffdfffffffffe7ffffff9fffef7feefffffffff3f9ffffcf3
  | 24 => 0x7f00fe00000001ff8001fff000387870f0000000f83f80f807f81c3c38780000007c1fc07c03fc0999933300000031ce1e31c1f1c
  | 25 => 0x7f00fe00000001ff8001fff0007fffffffffffffffffffffffffffffffffffffffffffffffffffefffe0000000003fffffc000000
  | 26 => 0x1ffffffffffffffffffffffffff
  | 27 => 0x0
  | 28 => 0x22224444000000610c086100410008811100000000018300781863c3c787ffffff83e03f83fc03f01fe03fffffffc00fffc001fff
  | 29 => 0x8000800000000060000001800000000000000000000000000035502a007fffffe4a40064800016666cccffffffce31e1ce3e0e3
  | 30 => 0x80008000000000600000018047c78f4fffffff07f07f07f8c7c021002200000000180c000061800000000000000000000000000
  | 31 => 0x4200440000000030180000c30000000000000000000000000000100010000000000c000000300
  | 32 => 0x9000a00000000063000001b0000000000000000000000000000000000000000000000000000000120014000000000c600000360
  | 33 => 0x20000000000000000f000000001000000000000000078000025002a0000000018cc00006d800000000000000000000000000
  | 34 => 0x8f0f1e1ffffffe0f80fe0ff00f804a815500000000319b0078db402540000000000018cd8000000012a000000000000c66c000000
  | 35 => 0xb3b766effffffe71ef3e71f1f79980330000000038c00038f8000c2c18380000001c1bc01c007c11ffe3ffffffffc1ffffc1fffff
  | 36 => 0x50d5a2aa00000190733790f1b6eaead555ffffffc9799bc978db51312222000000609c0c60806197f7efdfffffffcffdffcffe3ff
  | 37 => 0xd5d5aaabffffff92f33792f1b6aacad555000000c9719bc978db75756aaaffffffe4bccde4bc6daaa01540000000325000325e000
  | 38 => 0x100000000000000000e00000000000000000000000000003dfdfbbbfffffffcffcffcfc7dfabff57ffffffff25ffff25ffff
  | 39 => 0xc0c19180000000e00f00e0e0e0404088800000006006006070402000400000000030000030000000000200000000000000001c00
  | 40 => 0x80010000000000c00000c0000000000800000000000000007000000004000000000000000038011e1e3e3ffffffc1f01fc1ffc1f
  | 41 => 0x20204140000000600c00600e401000200000000030000030000002020444000000030030030382010002000000000180000180000
  | 42 => 0x280050000000006c00006c0000101020a000000030060030072008001000000000180000180000040008000000000c00000c00000
  | 43 => 0x2a2a00000000006d0cc8000000151500000000003686640000000a8015000000001b40001b400005050a2a0000000d81980d81c90
  | 44 => 0xaf2f5f5ffffffe6f8cfe6ffe4f97802f0000000037c00037f8000a8a95550000001b43321b4392454542000000000da1990180000
  | 45 => 0x30f061e0000000707f00700ff0181830b00000003807803807382fca9f557fffff9fe3321fc39255ffebffffffffcdffffcdfffff
  | 46 => 0xbf3f7f7ffffffe7f8ffe7ffe7fdd9dbbbbffffff3ec7e73eff3ccecec0000000001f63f380000017666eccffffffcfb1e1cfbe0e3
  | 47 => 0x7f00fc00000001ff8001ff00007fb57eaaffffffffce64ff87249c1838500000007c07007c03900dcd5baa8000003de3993de1c92
  | 48 => 0xfffffdffffffffffffffff0fffffb57eaaffffffffce64ff87249fcabf550000007fe3327fc3925fed5faabffffffff3993fe1c92
  | 49 => 0x840188000000006030000f86004000c00000000030000007c01c1c38580000007c07c07c039c1fedffebfffffffff39fffffc9f
  | 50 => 0x88c11980000000c60f00c0f8e040408880000000600600607040221042200000003180c03006181110232000000018c180181f10
  | 51 => 0x9001a0000000006300000fb0000000800000000000000007000223046600000003183c0303e3810102220000000180180181c10
  | 52 => 0x9503aa00000000633600ffb6804a815500000000319b0078db40000080000000000000003c0000128035000000000c660001f6c
  | 53 => 0x89d00000000000c63f600000004040988000000060060067f04022544aa8000000318cd833c6da1000240000000018000019e000
  | 54 => 0x2aaa55d40000006d6cc86d0fc915152aaa00000036866436872488291072000000181b0c1803f18113a277400000018c7ec19ff7d
  | 55 => 0x20204140000000600c00600e40100020000000003000003000000aab95770000001b5b3e1b43f3c5454aaa8000000da1990da1c92
  | 56 => 0x2000420000000060000060f000105a20f40000003037983007fb082c1078000000181bc01803fc0416083c0000000c0de00c01fe0
  | 57 => 0x20b54000000000606f36600000105a800000000030379b000000080810d0000000180300183f900412a8554000000c0c66cc1e36d
  | 58 => 0x2a2a55540000006d0cc86d0e4915482a5000000036b1803680d80a8015000000001b40001b40000416a87d4000000c0de6cc1ffed
  | 59 => 0x28bd53fa0000006c6ff66cfffe940029000000003600003678000a2f147e0000001b1bfc1b03ff85574abe8000000dadf90da1ff2
  | 60 => 0x2a0056000000006d00006df00015002b0000000036800036f8000aaf957f0000001b5bfe1b43ffc5454aaa8000000da1990da1c92
  | 61 => 0x2a2a57540000006d0cc86dfe4915152a000000003686643680000a8a80000000001b43320000000552aad54000000dac66cdbe36d
  | 62 => 0x2abf57fe0000006d6ffe6dffff955f880000000036b7ff0600000aafc0000000001b5bff8000000557e0000000000dadffc000000
  | 63 => 0x400080000000018000018000005ddfbbffffffff3ef7ff3effffcec01d800000001f60001f7c0006160c3c0000000e0de00e01fe0
  | 64 => 0x4084808800000180603180018620004000000000c00000c0000011312262000000609c0c6083e188181030000000300e003001f00
  | 65 => 0x48c891900000018c70c18c0f8824004800000000c60000c6000010312062000000601c0c6003e188181030000000300e003001f00
  | 66 => 0x4c0098000000018e00018e0000246648cc000000c63878c607c712302460000000631c006303e009119233000000318c1e3181f1c
  | 67 => 0xcf0f9e1fffffff8f80ff8ff00fa6664ccc000000c73878c707c713332000000000639c3c6000000999820000000031ce1e0180000
  | 68 => 0x54d4a9a8000001927331920fb6286850d0000000c83980c807d837732e667fffffe7bc3c6783e399f9f3f3fffffff1fe1ff1fff1f
  | 69 => 0xddd5baabffffff9ef3379ef1b6ae6e5cdc000000cf39f8cf07df35756aeaffffffe4bccde4bfedaaa01540000000325000325e000
  | 70 => 0xffeefdddfffffffffcf9ff0fcf7fb57eaaffffffffce64ff8724bffabf757fffffffff327fc3f25bbbb7777ffffff3de7ef3dff7d
  | 71 => 0x4c0098000000018e00018e000026664ccc000000c73878c707c710312062000000601c0c6003e188181030000000300e003001f00
  | 72 => 0x4000800000000180000180000026664ccc000000c73878c707c713332666000000639c3c6383e38981132200000031c01831c1c10
  | 73 => 0x40d481a8000001807331800fb6206040c0000000c03800c007c010342068000000601cc06003ec08181030000000300e003001f00
  | 74 => 0x40d50000000001807336000000206041c0000000c03800c07fc0102560aa8000006018cde03c6da8001040000000300000301e000
  | 75 => 0x4c9098a00000018e63018e01b0206ac1d5000000c0399bc07fdb50356000000000601ccde00000081ab000000000300e66f000000
  | 76 => 0x4cdc99b80000018e73f18e0fbe266e4cdc000000c739f8c707df13342668000000639cc06383ec0999933300000031ce1e31c1f1c
  | 77 => 0x4cdd10000000018e73f60c000026664dcc000000c73878c77fc7132566aa8000006398cde3bc6da980134000000031c00031de000
  | 78 => 0x6020c140000001e00c01e00e40266ecddd000000c739fbc77fdf53376666000000639cfde383e3899bb33300000031ce7ef1c1f1c
  | 79 => 0x6a2ad554000001ed0cc9ed0e4935006a00000000f68000f6800018393072000000781f0c7803f18c1c18380000003c0f803c01f80
  | 80 => 0x6c20d940000001ee0c01ee0e4035776aee000000f6be7cf687e79abab5750000007b5f327b43f24d581ab00000003dae003da1f00
  | 81 => 0x6e2add54000001ef0cc9ef0e4937006e00000000f78000f780001b3b36760000007b9f3c7b83f38d9d9b3b0000003dcf9e3dc1f9c
  | 82 => 0x60f0c1e0000001e07f01e00ff0301060a0000000f00600f007201bbbb7770000007bdf3e7bc3f3cdd99bb30000003dee1e3de1f1c
  | 83 => 0x6a00d600000001ed0001edf000357d6afa000000f6bfe4f687fc983d70fa800000781fcdf83ffdac0018400000003c00003c1e000
  | 84 => 0x6e95deaa000001ef6337eff1b6b7006f00000000f78000f7f8001b3f367e0000007b9ffc7b83ff8d5ffaffc000003daffffdbffff
  | 85 => 0x70f00000000001f07f0000000038007000000000f80000f800001bbff7ff8000007bdffffbffffedc55bea8000003de1993dffc92
  | 86 => 0x74f4e9e8000001f27f31f20ff67af874f0fffffff97f80f907f81c3c38780000007c1fc07c03fc0e1e00100000003e0fe00000300
  | 87 => 0x70f0e1e0000001f07f01f00ff07ffd7efaffffffffffe4ff87fcbd7d7afafffffffcbfcdfcbffdaea01d400000003e50003e5e000
  | 88 => 0x70f0e1e0000001f07f01f00ff0387870f0000000f83f80f807f81c3c38780000007c1fc07c03fc0e001c000000003e00003e00000
  | 89 => 0x70f0e3e0000001f07f01f0fff0384af155000000f8319bf878db5c0038800000007c00007c3c000e1e9c3d0000003e0fe63e01fec
  | 90 => 0x78f8f1f0000001fc7fc1fc0ff83c7c78f8000000fe3fe0fe07fc1c3d78fa8000007c1fcdfc3ffdae1eb0000000003e0fe6f000000
  | 91 => 0x7afaf5f4000001fd7fc9fd0ff93d787af0000000febf80fe87f81e8abd550000007f43327f43924f401e800000003fa0003fa0000
  | 92 => 0x7a2af754000001fd0cc9fdfe493d4afb55000000feb19bfef8db5e803d800000007f40007f7c000f1f9e3f0000003f8ffe3f81ffc
  | 93 => 0x7c00f800000001fe0001fe00003d7ffbff000000febffffeffffdebc3df80000007f5fc07f7ffc0f57feffc000003fadffffbffff
  | 94 => 0x7c95faaa000001fe6337fef1b6be7e7cfc000000ff3ff8ff07ff1f3c3e780000007f9fc07f83fc0f999f330000003fce1e3fc1f1c
  | 95 => 0x7f000000000001ff80000000003f800000000000ffc0000000001f8abf550000007fc3327fc3924f999f730000003fce1e3fdff1c
  | 96 => 0x7f00fe00000001ff8001fff0007fa07f00ffffffffc800fff8001fc03f800000007fe0007ffc000fe000000000003ff0000000000
  | 97 => 0x7f2aff54000001ff8cc9fffe493f907fa0000000ffc600ffff201fc03f800000007fe0007ffc000fe01fc00000003ff0003ffe000
  | 98 => 0x7fffa0a0000001ffffff9001b03fffc444000000ffffffc100c33fffea007fffffffffffe480000fffe0000000003fffffc000000
  | 99 => 0x7fff0000000001fffffe0000003fff8000000000ffffff0000001fffc0000000007fffff8000000fffff800000003fffffffe0000
  | 100 => 0x7fff0088000001fffffe0001863fff8000000000ffffff0000001fffc0200000007fffff8000600fffe0000000003fffffc000000
  | 101 => 0x7fff00a8000001fffffe0001b63fff8050000000ffffff0000d81fffc0280000007fffff80006c0fffe0000000003fffffc000000
  | 102 => 0x7fff5400000001fffffe6d00003fffa000000000ffffff3000001fffd0000000007fffff9800000fffe2000000003fffffc180000
  | 103 => 0x7fff8000000001ffffff8000003fffc000000000ffffffc000001fffd0000000007fffff9800000fffe2000000003fffffc180000
  | 104 => 0x7fffdc00000001ffffffef00003fffc000000000ffffffc000001fffe6660000007fffffe383e38ffff3000000003ffffff1c0000
  | 105 => 0x7ffff800000001fffffffe00003ffffa00000000fffffffe80001ffff8780000007ffffffc03fc0ffffc000000003ffffffe00000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xd40000001da652400000000000473000000a79a07c00000000001578000002498ffe000000000001fc0000000e65bf
  | 1 => 0x80000018800008000000000005f82f015eff01556fc000000001fc0f806f778066b6e0000000003e03c007bb40015b7
  | 2 => 0x1e30e607807e07b00f800000000cd06a031c7803154700000000057c2f814f768146b6e0000000003e03c007bb40015b7
  | 3 => 0x3e31e617827e17f02f800000001500a0094112097012000000000880400420810430080000000003fe1fc0f7bfc0f75bf
  | 4 => 0x67733e31a75e31d2fb800000000f187303c03f03d807c000000000000000000000000000000000003e03c007bb40015b7
  | 5 => 0x67f33e31bfde31dafb8000000033299518c38718e838c0000000151cab894156894416e00000000fce7dc6f0efc6fe0ff
  | 6 => 0x7e73ee37877e37f07f800000003f01f01bc1121bf812000000001e18f30d81dc0d981f800000000cca654630e1c63a0e3
  | 7 => 0xffe7fc6f7ffc6ff5ff
  | 8 => 0xa004002802402a0040000000000f80f001eed00056dc0000000002000000620000200000000000000000000000000000
  | 9 => 0xa005009042009041200000000033299518c38718e838c0000000078c3981e01f81ec03e00000000000000000000000000
  | 10 => 0xbe35e697c27e97f12f8000000055baaf4973bf4971ffc00000002a815024b08924b849000000001540a8125844925c248
  | 11 => 0xaa054092c22492e124000000004c126243203843108700000000220110209008208841000000001000801008001000200
  | 12 => 0xaa054092c22492e1240000000050e28c483fc04825f800000000280140241080241048000000001400a01208401208240
  | 13 => 0xabf55e92fffe92ebff800000005502a0496112497092000000002a815024b08924b849000000001500a8124844124c248
  | 14 => 0xbff5fe97fffe97fbff800000005f1af34be13f4bf897c00000002a815024b08924b8490000000015c2ac527845d27e24b
  | 15 => 0xee576ab3c72eb3f175800000007703b059e11259f8920000000033159aa8d14aa8cc55600000001540a8125844925c248
  | 16 => 0x1008801481881480c0000000000800400a40000a4020000000000402200520620520300000000001fcefdd6f8efd6fe2ff
  | 17 => 0x1008801481881480c0000000000a26d15b48ec5b48e28c0000000457e2fd34f76d347b6e0000000203f03e907bb6901db7
  | 18 => 0x1008801481881480c00000000008c5462a70c78a7160700000000422210528628528b01000000002011002903102901800
  | 19 => 0x1008801481881480c000000000080e40ca41ec0a4076800000000402200520620520300000000002001002900002900800
  | 20 => 0x106982349988f499c018000000080fc0fa41eeda4076dc0000000402200520620520300000000002001002900002900800
  | 21 => 0x1228901589a8558cc20000000008ffc7fa7deffa7df6fc000000047ae39d3e63fd3ef03e000000023c11c29f004a9f6808
  | 22 => 0x166d001799f8e00880000000000b0e58cbc1fc0bc2778000000005832c25e07e05e131c000000002cdb656f33f1ef3b8e3
  | 23 => 0x1888c41ca58a1ca2d0400000000d546a0ed6d52ed7692000000005fbefbdfe7ffdfff1fe00000002cdb656f33f1ef3b8e3
  | 24 => 0x1aa0d41dac225dae52400000000d0e68cec3fc0ec27f8000000006823407616a076134800000000331598b9cb1e39c5a1c
  | 25 => 0x1be0de1dfc225dff52400000000d5feafed7fffed77ffc00000006aa35076b6a976bb49000000003550003b5b548011000
  | 26 => 0xfffffffe11209404205004028a7fffffff0800400200000200003fffffff8040040008000000a0000000003ddbed7f7bf5ff7faeb
  | 27 => 0xfffffffe5572be25255a2512dbffffffff2a01501280001288003fffffff9458a70909540900b69fffffffc828430404a004005a0
  | 28 => 0xfffffffe5572be25255a2512dbffffffff3bb9df1ad3af1ae97dffffffff97dcbf89e95f89ecb7ffffffffcabe57c4a7bb44a35b7
  | 29 => 0xfffffffe8104108060008003807fffffff4002004020004000803fffffff955caf8949568944b6ffffffffceee77c6b4ebc6ba5f7
  | 30 => 0xfffffffec14618a06500a003d07fffffff4f9a7b43f03f43d9c7ffffffffa6493521981c2188e39fffffffd3009810c80410c4208
  | 31 => 0xfffffffee00700b04200b041207fffffff6ebb7f53b2bd5399efffffffffb75dbfa9d95ea9ccf7ffffffffdaaed7d4acab54a27b7
  | 32 => 0xfffffffef577beb5675ab553fbffffffff7abbdf5ab3ad5aa9fdffffffffbd01e82d50802d54481fffffffdc28e3160ce016087e0
  | 33 => 0xfffffffeff77feb7e77eb7f3ffffffffff7f03f05be1125bf8923fffffffbe59f72d99dc2d98ff9fffffffdf00f816c84416cc248
  | 34 => 0xfffffffefe37e6b7c27eb7f12fffffffff7fbbff5bf3bf5bf9ffffffffffbfddc02df9dfac30481fffffffdfee5416fcefc4b2000
  | 35 => 0xfffffffeff77feb7e77eb7f3ffffffffff7f03f05be1125bf8923fffffffb851c62c19c02c10fc1fffffffdffeffd6ffffd6ff7ff
  | 36 => 0xfffffffeff77feb7e77eb7f3ffffffffff75a3ac5973925971fa3fffffffa6493521981c2188e39fffffffdfeeffd6fcefd6fe7ff
  | 37 => 0xfffffffeff77feb7e77eb7f3ffffffffff7fbbff5bf3bf5bf9ffffffffffbf81f82df0892dfc491fffffffdfc0fc16f84496fe248
  | 38 => 0xffffffff018811483881480e807fffffff800400a40000a402003fffffffbfddffadf9dfadfcffffffffffdffeffd6ffffd6ff7ff
  | 39 => 0xffffffff19a8d54e38f14e2e8e7fffffff88d44aa61c68a607453fffffffc402205300005301001fffffffe23512a9871a2981d14
  | 40 => 0xffffffff540aa16d00016d14007fffffffaafd5fb69eedb68f6dffffffffd072865a0f605a03b41fffffffe3f71ee9f71fe9f7d1f
  | 41 => 0xffffffff41ca19683d81680ed07fffffffa00500b40000b402003fffffffd57eafdb4f76db47b6ffffffffeaaf57eda4ab6da2db7
  | 42 => 0xffffffff500a816c00016c04007fffffffaafd5fb69eedb68f6dffffffffd55eafdb4956db45b6ffffffffea81542da0002da2800
  | 43 => 0xffffffff55f2196d3dda200ad07fffffffaaf800b69eed0004003fffffffd502a85b40005b45001fffffffea3d53ad87ba2d81db4
  | 44 => 0xffffffff5ffaff6fbdff6fbedfffffffffaf0570b7c012b7da023fffffffd57eafdb4f76db47b6ffffffffeabf102da7bb6981800
  | 45 => 0xffffffff61cb19783f81784ef07fffffffb0e58cbc1fc0bc27783fffffffd57eafdb4f76db47b6ffffffffebff5fedf7bfedf7dbf
  | 46 => 0xffffffff7ffbff7fbfff7ffeffffffffffbbfddfbedfefbeef7dffffffffddfc005f6ff78022001fffffffeecb756fb0e1efba8e3
  | 47 => 0xffffffff540aa16d00016d14007fffffffa0e50cb41ec0b407683fffffffd072865a0f605a03b41fffffffeabf57eda7bb6da3db7
  | 48 => 0xffffffff55fabf6d3ddb6d1edbffffffffaafd5fb69eedb68f6dffffffffd57eafdb4f76db47b6ffffffffea91542da3102da3800
  | 49 => 0xffffffff99acd5ce78f1ce2f8e7fffffffc0c608e43c40e407c03fffffffd872c65e0fe05e13bc1fffffffebff5fedf7bfedf7dbf
  | 50 => 0xffffffff99acd5ce78f1ce2f8e7fffffffccd66ae73c78e717c73fffffffe64b3573981c7389e39ffffffff23592b98f1a3981f14
  | 51 => 0xffffffffe1cf19f87f81f84ff07ffffffff0c788fc3d40fc27d03ffffffff77fbffbdf7efbcff7fffffffffbbfdffdefbf7de7fbf
  | 52 => 0xffffffffffffffffffffffffffffffffffffbffffff3bffffbffffffffffff83f87ff0897ffd491fffffffff3dfbbfcffe3fcdffc
  | 53 => 0xfffffffffff001fffffe0088007fffffffffd7fafffd7affffd73fffffffffdffffff9dffffdffffffffffffc1fc3ff844bffea48
  | 54 => 0xffffffffd5febfed7ddbed1fdbffffffffeaff5ff6beedf68fedfffffffff67bb77b9f7c7b8bf79ffffffffffffffffffffffffff
  | 55 => 0xffffffffe1cf19f87f81f84ff07ffffffff00780fc2100fc22903ffffffff77fbffbdf7efbcff7fffffffffbbfdffdefbf7de7fbf
  | 56 => 0xfffffffffe0fe1ffc225fff5247ffffffffcf7eeff3ff8ff37ff3ffffffffd7fefff5ff6ff57fefffffffffc39e33f0ff03f09fe0
  | 57 => 0xffffffffffff01fffffff8cd207ffffffffff800ffffff0044003ffffffffff3fe7fffe97ffffd1fffffffffeffffffceffffefff
  | 58 => 0xfffffffff5ffbffd7fdbfd5ffbfffffffffaa7dcfeb380feabf83ffffffffd03e87f50807f55481ffffffffffffffffffffffffff
  | 59 => 0xffffffffffffffffffffffffffffffffffff07f0ffe112fffa923ffffffffe7bf77f9ffc7f9bff9ffffffffebff7ffaffb7fabff7
  | 60 => 0xffffffffff7fffffe77ffff7ffffffffffff07f0ffe112fffa923fffffffff7fffffdffeffdfffffffffffffbfffffefff7feffff
  | 61 => 0xfffffffffffffffffffffffffffffffffffffd50ffffffb6ce003ffffffffffc007fffff8022001fffffffffeffffffceffffefff
  | 62 => 0xfffffffffffffffffffffffffffffffffffffe60ffffffe756823ffffffffffcafffffff8966b6fffffffffffe003fffffc011000
  | 63 => 0xffffffff800c01c84001c805007fffffffffffffffffffffffffffffffffff83f87ff0897ffd491ffffffffc39e33f0ff03f09fe0
  | 64 => 0xffffffff992cd5ce6071ce278e7fffffffcc0660e72010e712823fffffffe26314729e28728be11ffffffff03182390f103901f00
  | 65 => 0xffffffff91ac95cc78d1cc0f8a7fffffffc80640e62000e602803fffffffe66b35739e3c738be39ffffffff3319a39cf1439c5f08
  | 66 => 0xffffffff980cc1ce4021ce25047fffffffccd66ae73c78e717c73fffffffe66334739e28738be11ffffffff3359ab9cf1e39c5f1c
  | 67 => 0xffffffff9e3ce7cfc07fcfb50fffffffffccd66ae73c78e717c73fffffffe66b00739e3c7203401ffffffff3351039cf1e2981800
  | 68 => 0xffffffffa98d51da7aa1da6fa47fffffffd0c688ec3d40ec27d03fffffffe66b35739e3c738be39ffffffff3f79ef9ff1ff9f7f1f
  | 69 => 0xffffffffba0dc1dec225dee5247fffffffdcd6eaef3d78ef37d73fffffffeae35476bea976bbe91ffffffff541a83b5844bb5ca48
  | 70 => 0xffffffff99acd5ce78f1ce2f8e7fffffffcc4660e72c50e716823fffffffe06304721e207203e01ffffffff775babbdf5ebbddf5c
  | 71 => 0xffffffffdd7effef657bef37dfffffffffecf76ef73ef8f717ef3ffffffff77fbffbdf7efbcff7fffffffffabfd7fdafbb7da3fb7
  | 72 => 0xffffffffe00f01f84201f845207fffffffeeff7ff7befdf79feffffffffff76bbd7bde3c7bcfe39ffffffffbbfdffdefbf7de7fbf
  | 73 => 0xfffffffff9efddfe7ff1fe6ffe7ffffffffcc7e8ff3d50ff37d23ffffffff873c67e1fe07e13fc1ffffffffc31e23f0f503f09f40
  | 74 => 0xfffffffffff001fffffe0088007fffffffffc7f8fffd52ffffd23fffffffffdffffff9dffffdffffffffffffc1fc3ff844bffea48
  | 75 => 0xfffffffff94fd9fe6721fe67f47ffffffffffffffffffffffffffffffffffffff07fffffffbb491fffffffffff983ffffff9d5a08
  | 76 => 0xfffffffffdffffff7ffbff7ffffffffffffcf7eeff3ff8ff37ff3ffffffffe73f67f9fe87f9bfd1fffffffff35fabfcf5e3fcdf5c
  | 77 => 0xfffffffffffaa1ffffff6d9c007fffffffffd7fafffd7affffd73fffffffffdffffff9dffffdffffffffffffc1fc3ff844bffea48
  | 78 => 0xffffffffc1ce19e87d81e80fd07ffffffffffffffffffffffffffffffffffffff57fffffffbbeb9fffffffffffdebffffffdf7f1c
  | 79 => 0xffffffffd5febfed7ddbed1fdbffffffffea0750f6a000f68a803ffffffff77fbffbdf7efbcff7fffffffff839c33d0fb03d01fa0
  | 80 => 0xffffffffd9ced9ee7da1ee2fd47fffffffeeff7ff7befdf79feffffffffff57faffb5f76fb47f6fffffffffab1d63daf103da3f00
  | 81 => 0xffffffffddfeffef7dfbef3fdfffffffffee0770f7a010f79a823ffffffff77fbffbdf7efbcff7fffffffffb3ddbbdcfbe3dc5fbc
  | 82 => 0xffffffffe1cf19f87f81f84ff07ffffffff0e78cfc3fc0fc27f83ffffffff77fbffbdf7efbcff7fffffffffbb5debdef1e3de7f1c
  | 83 => 0xfffffffffe0fe1ffc225fff5247ffffffffaffdffebfedfeaffdffffffffffffffffffffffffffffffffffffc1fc3ff844bffea48
  | 84 => 0xffffffffff7fffffe77ffff7ffffffffffff07f0ffe112fffa923ffffffffe7bf77f9ffc7f9bff9ffffffffffffffffffffffffff
  | 85 => 0xffffffffe1c219f87f80200ad07ffffffff00780fc2100fc22903ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 86 => 0xffffffffe9cf59fa7fa1fa6ff47ffffffff0e78cfc3fc0fc27f83ffffffff873c67e1fe07e13fc1ffffffffc38823f0ff01001700
  | 87 => 0xfffffffff1ef9dfc7fd1fc4ffa7ffffffff0e78cfc3fc0fc27f83ffffffffaf3d67ebfe97ebbfd1ffffffffd41e83f5844bf5ca48
  | 88 => 0xfffffffff9cfd9fe7fa1fe6ff47ffffffffaffdffebfedfeaffdfffffffffd73ee7f5fe07f57fc1ffffffffeaff7ffaceb7faaff7
  | 89 => 0xffffffffffcff9ffffa5fffff47fffffffffbffffff3bffffbffffffffffff83f87ff0897ffd491fffffffff3dfbbfcffe3fcdffc
  | 90 => 0xfffffffff5ffbffd7fdbfd5ffbfffffffff8f7cefe3fe8fe27fd3fffffffffffffffffffffffffffffffffffff983ffffff9d5a08
  | 91 => 0xfffffffff5ffbffd7fdbfd5ffbfffffffffae7dcfebfc0feaff83ffffffffd7fefff5ff6ff57fefffffffffe81f43fa8403faaa40
  | 92 => 0xffffffffffffffffffffffffffffffffffffbffffff3bffffbffffffffffff83f87ff0897ffd491fffffffff3dfbbfcffe3fcdffc
  | 93 => 0xfffffffff80fc1fe4221fe65247ffffffffffffffffffffffffffffffffffff3fe7fffe97ffffd1ffffffffffffffffffffffffff
  | 94 => 0xffffffffff7fffffe77ffff7fffffffffffcf7eeff3ff8ff37ff3ffffffffe73f67f9fe87f9bfd1fffffffff35fabfcf5e3fcdf5c
  | 95 => 0xfffffffffe02a1ffc2242590007fffffffff0000ffe1120040003fffffffff7fffffdffeffdffffffffffffff5febfff5ebffff5c
  | 96 => 0xffffffffff2ff5ffe275fff7ae7fffffffff07f0ffe112fffa923fffffffff83f87ff0897ffd491fffffffffc0e03ff8449618240
  | 97 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff9dffffdffffffffffffe9ff3ffce4bffefe8
  | 98 => 0xfffffffffff501fffffe90c9207ffffffffffa20ffffff4154823ffffffffffc007fffff8022001ffffffffffe003fffffc011000
  | 99 => 0xfffffffffff2a1fffffe2598007ffffffffff90cffffff1045683ffffffffffc257fffff8122a29fffffffffff003fffffe911800
  | 100 => 0xfffffffffff4d5fffffe86ab8e7ffffffffffa60ffffff4354823ffffffffffd047fffffa022e01ffffffffffe57ffffffc4b35b7
  | 101 => 0xfffffffffff7ddfffffeb6ebfe7ffffffffffbdfffffff5aedfdfffffffffffdc67fffffac32fc1ffffffffffee03fffffd619240
  | 102 => 0xfffffffffffaa1ffffff6d9c007ffffffffffd50ffffffb6ce003ffffffffffe807fffffda23001fffffffffff103fffffe991800
  | 103 => 0xfffffffffffcc1ffffffcead047ffffffffffe00ffffffe446803fffffffffffc07ffffffe33481fffffffffff983ffffff9d5a08
  | 104 => 0xfffffffffffee1ffffffefbd047fffffffffff80fffffffc66903fffffffffff357ffffff3abe39fffffffffff983ffffff9d5a08
  | 105 => 0xffffffffffffc1fffffffeed247fffffffffffd0fffffffeee903fffffffffffc67ffffffe33fc1fffffffffffe03fffffff19a40
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xcbe05448a4cbe05a6b14d3e05448a4cdd6596874c0cb5628a4c44a144854c0cad44854cdc39be874d05654a874d049562874d2439ca6f4d34394e874d3c0162874
  | 4, 0 => 0xcae064eb1452e23030e7420974787aca7914b9b873ddbe8a5c8439e4e037ae22b2f2529e5741596b2c514ba4822c514865cbe064eb1452d661cf8791bd71185acb3514b95c0b1d628a5d261a1caa452d661ce6719bd71781872a914b88acb514a795c4439e4e037ae9302c758a2972b818728914b93c0d91b0b15c4605448a42ae8303596c1bd72b818734d62b88c0d1d9e8a5c8616b2cb452e921ca7431bd72581922c514b88c0b4d62855c9e06c8a5452e93030e51229711599a32cdeba0c0cb962805
  | 4, 1 => 0xc4616c5227dae06b32c58a297490e552290cb88873c9be6f5c46060aeb452e22b2f24f1f972f8158a6d14ba4c3c39548a5c4616c50e6c2e225d2858a157110e79384deb9bc3c39c08a5c4589e4cb37ae9f02b14da2973759873dcdeb81974ad62855c4565a89e3f2e230300782297115979b2cdeb92c0d654a8a5acc39eef6452e4f03596c1bd7258192ac514ba6acc39ee8a5c9e065cb1402e061ce758a297490558a290cb88c0b41628a5873e1e4e037ae22e30e701bd7498782ac514b88c0c91b88a5
  | 4, 2 => 0xcbe065cb142ae22510e512017118193a8914b88bd4a1448a5c4606fa9b452e5f032e58a297037a95a8914b88c0d65988a5acc39f2f237ae9f032e58a29710f27032cdeb88c2d89968a5c4606b2d63f2e22512758a297032b93ac514b7a95ca1628a5c4606eea2452e05f0e0659bd7118189ac514b8ac0c49628a5c46065ca242ae22b2e3639bd74159873dcdeb59913e1e46f5c4606c8d837ae22ad0e729bd74f0058a290cb88bbca9628a5acc39eaf237ae22b2d4659bd74f87802c514b88acc7d3c865
  | 4, 3 => 0xc4606f4d337ae23032658a296b30e7c3ccdeb8bc0c15628a5
  | 5, 0 => 0xc4606b29e450f5b1159873ede66f6c46064ab1450b5b1181a5c39f66f6c45faef0058a29b11596a32d628a6c4606b30858a29b2d8187401628a6c9606b30058a29b1181acc814a8a6c46061ce153a29b1181873f1628a6c4606bf2258a29b112585ac514866c452a690e58a29b1181ad439f66f6c45665d28589e5b116cacc39ee8a6c8616b32258a29b2181acc894a8a6c9e06b32e58a29b1181acb60f26f6cde06b33858a29b4388c0d65b06f6c8616b30e53a29b1162873c9626f6c46064eb1451e5b11818733d146f6c45d61cde58a29b2b81accc1628a6c8606b2b14517db2181b7c394e8a6
  | 5, 1 => 0xc4606d5494da29b4159873dd628a6c460664a7451bdb118187381146f6c460600ed58a29b1181b1439d06f6c45ea510058a29b116587381628a600623032758a2971181b4c39d86f6c456612f258a29b1181b2361628a6c65661cb145219b4981acc39f66f6c4606f52e51229b115687395628a6c456644b14518db1159a6439628a6cde061ce058a29b4b88c0cb962796c0d65628a3217db1181aca95142d6c4606b71858a29b3581acc39548a6c9e06b30e55229b115985a9514866c46061ce858a01b1181acce9b8796c8596b30e58a29b1581acac53c8a6c4606750558a01b1181872dd628a6
  | 5, 2 => 0xc0be1c0cb58a29b11817031d628a6c4606b31d58a29b1181acba18e6f6c46065cb145215b2b81acc39f66f6c5606b31858a29b115987351626f6c45661cf2701bdb1162873ede46f6c9e06c8b14f229b118192c39548a6c46065d0e51201b118185b3d628a6c4606c5494f229b4181aca79146f6c4606c50e7b9bdb1165acd253c8a6c4566a4cb58a2980188873c9c06f5c46064f0058a29b1181873edc06f6c4565c6c758a29b1159873c9548a6cde06b3494f229b4981872c5548a6d26065d0e58a29b118187401d68a6ca606cf0e58a29b1181873810c6f6c9e06b2cb58a29b1381acc39f66f6
  | 5, 3 => 0xc4606bf3a589e5b3d81bd401628a6c4606b2dc65a29b1f81acc89628a6c4606c50e6c1bdb1181acb2d4a8a6c4439d0e358a01b2788c0d654a8a6c8e06b33258a29b1159ab439ee6f6c7e06b30e7ba29b1185b1439f66f6c4606b355659bdb2181b0c39628a6c46061cb145169b1181a4b3d628a6c46061ce853a0db118192b2d628a6c4606b2f7651bdb2b81872c5548a6c7e06b32158a29b118180ac514316c4616b3224f229b1181acb753c8a6c46061ce258a29b2788c0c95628a6c4606b3496c1adb112892c39628a6c4606c8b145121b030e5cad9628a6d0606d30e58a01b2b8199495628a6
  | 5, 4 => 0xc4606d70e50a29b1d81acc79628a6c4606c5227d9bdb2181873edc06f6c5e06d30e58a29801a0c0d654a8a500623037a5122971d85acc39628a6c45661cf2589bdb11818733d628a6cae06170058a29b2981acc39d68a6c4606b31f4f229b4181acc95628a6c9606b33a58a29b1159873c962976c9e06df0e53a29b1181872a9147f6c4606b2fb529e5b1b81acc39f66f6d2606ad0558a29b4981acc39d68a6c86061ce0451bdb1181acc89548a6d2606930058a29b1181accf53c8a6c4606b2a5431e5801a0c0c95628a5c4606db0e70229b4981acce5628a6c6e06c50e58a2980159873e1e46f5
  | 5, 5 => 0xd0606c70e58a29b1181acc39d06f6c46061ce155229b030e7ab7d628a6c45661cd558a19b1181acc2db06f6c4605628a3097d80188c0cc9548a5c4606b30e45115b1181a4cb962806c9e061cb145165b1181802c514346d35661cb145219b2781b1439628a6c4612b31e58a29b2b81acc39d68a6c4606b3227d9adb3565acc39628a6c9d96b30e58a29b116f873c94e8a6cae06930058a29b11598738d628a6d06061ce058a29b3781bd401628a6c4606f50051229b1181acd25388a6d36061cb153a29b1181b24e962776c46065d0b58a01b2381acce962796cae061ce858a01b1181bec394e8a6
  | 5, 6 => 0xc4606b2f2659bdb1159872c552866c45661cfb791bdb1181b7c39448a6d2623030558a29b1185acc894a8a6c4606b2dd52a29b1181acd25b06f6c4606f5414da29b1181b7c794e8a6c4606b30e37979b030e7c381146f6cde064b0e58a29b11816c33d62796ca606d30e58a01b118192c39448a6c458a1cf258a29b118192ac514786c4616b2b14517db1159a9439f66f6c4566690558a29b1181802c514846c4566a70e58a19b2181b4c3962806cfe06b30558a29b45599a439628a6c4606b30e692c5b3959873c9628a6c46064add58a29b3759873c9628a6c4606f5007d9bdb10f27032d628a6
  | 5, 7 => 0xc46061cce58a29b118187315628a6c45661cf2571bdb1159873513c6f6c4616b32253a29b030e58a28b6596c4439e4e0589bdb2b8182ac514806c7606b33258a29b3759872c50c6f6cde06b32158a29b4981872c5144d6acbe1e4cb58a29b1181ad445628a6c4606950e58a29b1181acd09388a6cde22b30e7ba29b1181b4d253c806c4606b33a551e5b1381ad439628a6c45c6b2cb58a29b115979329628a6c4596b30e52a29b118192c39f66f6c46061cfb37985b2159873c9626f6c46065d0e58a01b1181b232d628a6cde06b30e52a29b1182ad439628a6c0c39f6f8701bdb1181b1cd9628a6
  | 5, 8 => 0xc46061ce8701bdb118188b81628a6c45f2b30258a29b1181acc89f66f6d0606b2b14da29b1181acd093c8a6c4e061ce058a29b115695439628a6cae061cb145135b116dacc39e48a6d0606b30b52a29b2f81802c514856c4439eedf56a29b4f81acac53c8a6d26061ce058a29b218187381628a6c0d65ccc758a29b1181a3c39c08a6c4596b32258a29b2181acc39d06f6c45661ce8719bdb1181a4b3d3c8a6c4606b3217d9bdb1181b1439ee8a6cde06b32258a29b1181acb71948a6c4606b32251229b1382acc39628a6c46069b0e58a01b1181b1485628a6c4606df0e72a29b1181acc79f66f6
  | 5, 9 => 0xc4606c4cb451bdb1181acb2d548a6cde06b33258a29b030e7439962806c4439f6f2701bdb4159873c9628a6c9e06b29e451bdb115958a28c65f6acc39eef556a29b3b8187381628a6c460692e04f229b1159873c93c6f6cae061cec53a29b1181acce9b88a6c46061ce061229b2f81acac53c8a6c4616c50e7da29b110e79381146f6c45661cf275a29b4781acc01628a6c4606632558a29b4981bc401628a6c0d2e1cf858a29b2159873ede46f6acc39f0f2589bdab32b94439628a6d2606b3494f229b4181acd1d3c8a6c4606eeb14da29b035a873e1628a6c0da2b30e58a29b2181acc39ee6f6
  | 5, 10 => 0xc46064eb145215b2781b24e962796c8606c52258a29ab30e7c3c9146f6c8606c50e53a29b4181802c514806c46061cb145185b1159aa4395a8a6c9606b2b14f229b1185873edc06f6c9e06b2a5451e5b1181accc9f66f6cae065d0e58a01b1181bd319628a6c455a1ca7431bdb3759872c514356c4606b33a6e9adb1181873edc26f6c4606c30e7ba29b1181b13ed966f6c9e06d30e58a01b118587381146f6c4606ad0e51229b1159873c962836cc606b3494f229b2185acc39f66f6c6e0eb30e58a29b118193c95628a6c4606c32158a29b2581b1c39628a6c46061ce1451bdb1181bd2c5448a6
  | 5, 11 => 0xc46061cd358a01b11816fb29628a6c45de00b145219b1181acd1d368a6c6e06b3494f229b2781acc95628a6c4582b30e58a19b4159802c514866c4606a2c658a29b1181accd9b88a6c460674b13c965b178187401628a6c4606c53a589e580193c0c95628a5c4606c8c758a29b1165acce962796c8606b3227d9bdb1181acbed3c7e6d05661cb1431bdab30e7dbe1e46f6d2623030e55229b2b81b4cc9628a6c46061cdf431bdb1169873c962806cde06b33a589e5b1181bd33d628a6c4606b33a659bdb1181bd34d628a6c45661cfb3798db11818737d146f6c4606b29e431f9b1181992c5548a6
  | 5, 12 => 0xc4566530e58a19b1359873c9628a6c4606b2d8529e5b1181acd1d4a8a6c46061ccf52a29b11818729d14826c85661cf258a29b1181b4c3962826c4606b29f451bdb0359873e9628a6c4606b2b145129b118199a9d14836c460664e858a01b1181bec01628a6c9e061ce058a29b1181a3c95628a6c46061ca245201b035995c39448a6d0606b2d858a29b4181acc1d628a6c2d661cfb7c1bdb1581adc39628a6c452e1cf258a29b1159a4b513c8a6d0606b30558a29b1181acc39ee836c8606f50058a29b1181acac514496cf5661cb145219b490e58a9d14866c456a1cf258a2980193c0d654a8a5
  | 5, 13 => 0xacd4a1cf858a29b2b8192c39628a6c4606f5596c1bdb1185acc39d06f6c0d661cd86b9bdb4159872c514356c46061ce158a29b1181b132d628a6c45661cf7791bdb2b59873c9628a6c4596b2cb58a29b4388c0d65448a6c8606b31e58a29b118185381628a6acc39cce358a29b1156822c514866c46058eb145201b4181b2439628a6d2606b30e52a29b2181acc394a8a6d259ab30e58a19b2b819e439628a6d25a61cb14521980188c0d65143d5c4606c5224f229b115994439448a6c0d6644fb7c1bdb218192c39628a6c7e06b30e7d9bdb1181acac4f2586c4606b33275a29b1159873dd5a6f6
  | 5, 14 => 0xc4606c4b14517db1181acc39a66f6c46065d25589e5b1181bbcb9628a6c9e06b2b14da29b1159a7c39628a6c4606b30e5aa29b3759873d162866c8616b30e7da29b1159873f5628a6c4606b2dc4f229b4b88c0b1d628a6c9e06c90058a298019bacc39ee8a5c4606c8a5451e5b11599a439f66f6cb6061cb153a29b1181acb6162856c4606b30e6b1bdb2b81acc79628a6c4606c70e6e229b4981acc89628a6c4606b2d8589f9b03599bc39628a6c7606c50e58a29b1181b6c39d08a6c8606b30e7ba29b1159872c514636c4606b30e78229b1181b23753c8a6cdd66690e58a29b3759873dd5a8a6
  | 5, 15 => 0xc4606df0e6fa29ab30e58a28c8636c4606652e58a01b1181acc39f67d6c45661cf8791bdb1125873c9628a6c4605629b45215b1159872c514676c9e0600b145201b1181bd4a9628a6c45eeb30e58a19b115994439628a6cde06b30e7d9bdb11817db81966f6c4606f49b451bdb1181803c5628a6ccd661cb145219b2d81acccd628a6c4606b30e779bdb2159872c514636c45ea00f258a29b11817032d146f6ca606b33258a29b1181b7d25368a6c45661cd452a29b1185b1489628a6c4606c52252a29b2d818729d14836c8606b33258a29b11598a439628a6d259e1cb145219b1173acc39508a6
  | 5, 16 => 0xc46065d2758a29b1181bd2c514476c4606f51c58a29b1181acc39b48a6c4606b30e51229b1181bd4b962776c45ea5d2858a29801a7c0c01628a5d3e06ef0058a29b3759873dd628a6c0cba570e58a01b4165acc39628a6c46064b0558a29b037a974ad628a6c0d661cf77a9bdb1159873b9628a6c4616b31e58a29b1181822c5147f6c4606b30e7d9d5b1d81b4c3962806c9e06b2d858a29b1181acac514606c460600b145065b1181b1ce962796c46065d0058a15b4f59872c514866c0d661cf8791bd80188c0ac514195c4606b32e589f9b11819d3816279600623032e58a1571181872c514626
  | 5, 17 => 0x33759873dd14866c46065cb1401e5b1181bd455628a6c45661cd158a2980197c0c01628a5c46065f0058a29b1159993c9628a6c8e06f50058a29b1159873cd626f6
  | 6, 0 => 0xc4606b34d872c514e00c4606b33a58971b1181acc3962a44538030359872c514026cde06b30e58a282cf88c0d661cc858a29f1181b7c39629b453e23035987351628a7c4606b30e622c514e00cb606b30e58a29b1181b6d661ca64538030359872c514006d0606b30b802c514f88c0d66ad0e52a29c0188acc39548a023622cd59ab43962867c45a6ad0e58a290cf88c0d6644a7451bdf1181acc39e2b1453e230359a42c53a8a7c4606c50e7dac4def88c0d661cb1451f5f1181acc39628a053e230359872c5142e7c4606b3494f2286cf88c0d6602b1450d9c01a0c0d6674b1453622b334872c514517cae06b30e58a286cf88c0d660ab14f229f1181b2415628a3cbe570359873b1628a7
  | 6, 1 => 0xd2606b30e58a2912f88c0d661ce858a01f1181acc39f66f0b3e4f0359872c54e8a7c45666b0e58a290cf99c0d661cb156a29f1181afc39629e453e22b30e7bac55a8a7cde06b30e58a28dcf88c0c3962a74520df2b81c05661cb14538031181acc1514366c4566ad0e58a18def8fc0d661cb145219f2181acc39628a3638032181b1439628a6c4606df599d2c4f2e00c456596b14501180188c0c39d0b14036230362872c514167c4606b335872c4f2f88b2d661cb145059f2781acc39628a4038031181acc8914366c4606b30e58a28f8f88c0d661cb154229f4181acc3962b0453e57035999439628a7cf606b30e85ac514fa0c0d661cb1451e5f1181acc39628a34be430359abc39628a7
  | 6, 2 => 0xc45661cf258a2900f88c0d661cb258a29f1181b2439629e453e23036f9d4394e8a7c4606df0e53a2874f88c0d661cb1450f9f1181b7c394e8a28be230376acc39f66f7c4606b356912c514f88c0d65ba9e451e5c0193c0c39628a05b62303598cc39628a7d2606b30e58a2818e00c4606ad0558a2980188c0c39c08a37b0031181acc39d68a6c4606b29e451e4def88acc39629d45219f115987361a8b1453e23035987379628a7c4606b30e552290ce00d2606b2b14505980190c0d65628a0b36230362872c5146e7c4606df0e85a9d14f88c0d661cb14513df1181acc39b2b1453e22eb59873c9628a7006430359873ecded90c0d8ab30e58a29f1181accc9628a3fbe23033c872c514807
  | 6, 3 => 0xc4606b30e589bc52f90c0d8a1cb1451bdf1181b7d261ca7453e23035965ac514867c4606b30e58a2842f88acc39e4b153a29f1181aac39c0b14538034981acc3962516c4606df0e742c514f88c0d661cb14b8a5c0190c0d661cb128b6570359872c5146c7c4606b30e58a284cf88c0d661cc24510df118192c39628a403e230369872c5007970062302e058a282cd88acc39eef258a29c0188acac4a2160230031181873edc06f6c4606b33a6eac514f99c0d661cb153229f1181acc39628a353e230361872c5146f7c9e06b30e58a2816f88c0d661ce0451bdf1181acc39f66f373e230362873ed146f7c4606b30e7daa914f88c0d761cb1450c5c0188c0d661c8a1cb6230359872c514117
  | 6, 4 => 0xc45661cf258a2816f88c0d663cb145201f1159873c9628a113e23037a8729d146f700623030e702c4a2c00c460514360b02db1181b4c3962803bbe2303629d439628a7c4606c50e58a28a2f88accd6690e58a29f1181acc394a8a403e22cb599d439628a700622b2f265ac514c00c4606b332450d9b2781acc01628a3cbe83035987401628a7006221cf258a2816d88c0d661cb145081f1159aa4d21cb1453e230359872c5144c7c4606f5596c2c514f88b2d661d0b58a29f1181ab4394e8a37be230369872c55a807cde06b33a872c514f88c0d668b0e55229f1181acc39f6e037be230759872c5146b7c4606b3418729d14f9bc0d661cb145145c0199c0d661cb145362303599d2c514787
  | 6, 5 => 0xc4606b356992c514e00c4606b3494f145b1181acc39628a13b8032b81acc396251600623032558a28f2d88c0d661caa4e229f1167ab439628a433e23032591c39628a7c4606b30e58a2856f88c0dea00b1450d9f118192c39628a05be23035999ac514837c4606c549872c514f88c0c961cb150a29f4181acc39628a37be23035987359628a7c4566690e58a290cf88c0d65629e450b5f1165acd261cb1453e22b30e7bab514867c4606b30e53a9514f88c0d66750e7d9bdf1181acc39f66f28be230359872c514747c9e06d359872c514e00c45661cb145089b11599a43962a3453e22b30b58a79148670062303596ea7914d9bc0d66930e58a29f1181acc39f66f0fbe2303598742df66f7
  | 6, 6 => 0xc4606b31a872c514f88c2d66450e58a29c01a7c0d661cb1453622d359873c9628a7c4606b30e58a5d0cf88c0d6644b145201f4981acc39628a3cbe430359872c5147970062303599d1e46cda7c0ddeb30e58a29c0193c0d6600b14530031181aca9514796c4606b335872c4f0f88c0d661ca54502df1181bd565628a243e230361872c5146e7c4606b33058a290cf9bc0dbab30e58a29f1181b7d6596b1453e23035992ac514797c4606b30e58a28bef88c0d66930e7d9bdf1181b05661cb1453e23030e58a9d1485700622df0e53a2808da0c0d661cb1451e1f1181acc3962a2453e230359872c5144b7c4566690e7dac514f88c0d661cfe58a29c0188c0c38a23605b003118187295140b6
  | 6, 7 => 0xc4606b3569d2c4f2f88c0d661cd358a29f1181acc3a06b14538031181912c5140b6c46061ce06f2c514f88c0da61cb1401bdf1181872c54e8a3fb8031162872c514046c46061ce058a28f2f88c0d666cb1451e1f118192c39628a1b3e230364acce96279700622b30e792c4dec00c46061ccf58a29b1181acc8962a7453e22b30e7a2c514867c4606b30e58a2828f88c0d661cd852a29f1181acc39628a0ebe23036992c39628a7c4606ad0e58a6d14f88c0d661cfb58a5df11818738196b1453e23036f802c514797c4606b30e632c514f90c0d661cb156a29c0188c0d9274b13cb623035958a29004a7c4606b3494f228d6fa0c0d66750b58a29f1159873c9628a1b3e22b356872c514357
  | 6, 8 => 0x6230359873eccac00d26061d0058a29b1181acc59628a1b3e230359a4ab53c8a7c4606b30e64ac514f95c0d661cb156a29f1181acac514652fbe6f0359872c53a8a7c4606b329872c514e00c45661ce358a29b1181b1c39628a3cbe23036f873ed4e8a7c4606b30e58a2866f88c0d667b0e58a29f1181acc39d2b1453e2f0359872c514367c4606b347802c514f88c0dcab30e58a29c0197c0d661cb14536230359872951436700622b30e7d9bc08d92c0d661cb1451e5f4981acc3962a6453e230359872c51c8a700623030e58a284ad88c0d661cb1450edf1181b4d661ca5453e23036f8729d14867c46061ce058ab514f88c0d661ccf58a29f1181b6d5a1ca7453e23035997c39628a7
  | 6, 9 => 0xc4606b30e6dac514e00c4606f52e58a29b1181acc39628a3d3e230356873a1628a7c4606d30e58a00aaf88c0cca00b145201f1181b4c3962800b38031181992c54e8a6c4606c50e58a290cf88c0d661ce8589b1f3781acc39f6b14538032781acac514166006230359873a0ded90c0d661d0058a29f1b81acc39628a35be230359872c5140d7c4606b30e58a28acf88c0bedc0cb58a29f4981b35661cb14538031159872c514106c46061cb145170b2f95c0d661cb1451ddc0188c0c39628a3d3622b30e7fac514867c46061cf2702c514f88c0d661cb14aa29f1181accfe1cb1453e23035965ac53c8a7006270359872c514d88c0d661cef58a29f1181acc3994b14538032981acc39628a6
  | 6, 10 => 0xc8606b30e58a18dee00c6606b30e58945b1181acc39e8b137b8031181acb2d1436600623037a802c4a2d88c0dea5d0058a29f1181872c5368a403e470359872c51480700623033258a2816c00d0606b2b14f22980188acc39628a38362303598dac514487c4606b30e58a2888f88c0db21d0058a29f1181acc3968b1453e230359872c514737006230359873dcded88c0d661cb149229f118187401c0b14538031181ab439548a6c45661d0b7bac514f88c0d6600b1451f9f1181b1439628a32be230359912c514367c9e06b33a58a28f2f88c0d661cfb431bdf1181acc39628a193e830359872c51451700623030058a290ad88c0d661cec53a29f1181b1439f6b1453e23035987419628a7
  | 6, 11 => 0xd1e06b346872c514f88c0cba1d0058a01f1181acd5996b1453e570359872c55e8a700622b30e792c4a2d88c0c39c0c658a29f1181acc79628a363e230359872c514057c4606b30e58a2872f88c0d665d0e58a01f115687401628a433e230b59872c5146c7006230b62872c514c00cae06d30e58a01b1181bbd65629e453e23030e702c5146f7c4606b30e75ac514f88c0c39eedf58a29f1181acc39628a31be430359873ed626f7cae06b30e802c514e00c46065d0e58a01b1181accc1628a3fbe230359872c514097c4566ab0e792c514f8dc0d661cb1451e5f1181acc396299453e230359873ecde657c4606b30e58a2d14f88c0d6594b145219c0188c0d6e1c8a1b30031159873ede46f6
  | 6, 12 => 0xc4606b30e58a28f6e00c6e06b30e58a29b1181accc9628a1b3e6f0359873d1628a7c4606b332762c514f88c0d661ce458a29f1181ab401628a3cbe7b0359873fd628a7c9606b30e58a28f0e00c460674b13c82db1181acc39628a033803118192c3962516c4606f55965ac514f88c0cba4b0e58a29f1181acc394a8a1e3e23035687415628a7d2606b30e58a282cf88c0da6750e58a01f2181acc39628a0b3e230359a4a79146f7c4606d30e58a00a2f95c0d661cb1451bdc0193c0d6674b14536230359873b5628a7006230369992c514c00c4566690e450d980188c2d661cfb37b6230374acc39628a7cb606b30e58a2906f88c0d6674b1539e5f1181873edc0b137be230359a0439628a7
  | 6, 13 => 0xc4606b30e58a280ee00c4606b3227d9bdb4981b6d661cb1453e22b30e7932d628a7cde06b30e58a7914f88c0d8ab32258a29f1181acd1e74b1453e430359873ed146f7c4606b31658a2862f88c0dda1ce058a29c0188c0c39628a093623036a872c5368a7c4606f50058ab514f9bc0d661d0c58a29f1181b6d661cfb453e23030e702c514257c4606b32258a28d8e00c4606c52258a29b1181acb75629e453e230b62872c5146f7c4606b30e7a2c4dcf88c0d6a1cb14507dc0188c0d661ca528b623030e702c514167c5e06b30e58a2862f90c0d661cb1451b9f1181873a1628a4038031581acc3914366c4606b30e58a4d14f88c0dbe1ca74f229f1181b7cba1cb1453e230361872c514867
  | 6, 14 => 0xc4e06b30e58a283ef88c0dbe170058a29f1181acc39f69e37be22cb59872c514087d2606b33a872c514f90c0d66750e58a29f1181acc39628a2bbe430359872c514517cae06b33258a2900f88c0d6674b13c8d9f1159873c962ad453e23035958a9514797c6e06b30e58a28def88c0d66a90e58a29f1159873c9bcb1453e23030e7db81146f7c8606b30e85ac514e00c4605629f4502db4981ab43962a7453e230359872790c6f7c460ab30e58a283ef8cc0d661cb145141f1181bd2c53c9b453e22cb59872c53c8a7c4606b30e58a2882f88c0d661ceb45219f1181acc39628a093e230379873fd628a7c4606b30e58a281ef88c0d66ad3058a29f1181bd401628a3bbe570359872c514557
  | 6, 15 => 0xc4606df49802c514f92c0d661d0b58a29f1181acc395aa5453e230359992c5146c7c460600b145200f2f88c0d66510e58a29f1181acb2d62a7453e230359873b1146c7c4606b30e7dac506f88c0deeb30e58a29f1181acc39b88a3cbe23035982ac514187c4606750e702c514fa4c0d66930e58a29f118187381628a28be430359a4c39628a7c4606b30e58a2902e00c4606df0e450e9b118187381628a0fbe230359872c50c8370066f0359872286cd88c0c961cb156a29f1181acd3a1cb1453e830359873ed628a7006230359a3a7914d88c0d8a44b1451bdc018cc0d661cb1453692b356872c514867006230359912c4a2c00c45a61cb140011b1181b14394e8a37be230359872c5141c7
  | 6, 16 => 0xc46061cba5b2c514f88c0d661cb1450d1f1181acc39628c453e230359873a1626f700622cd59872c50cd88c0d661cb146a29f2b81acd261cb1453e230369873ed62807c7606b30e58a9d14f93c0d661cb1451e1f3781bd5661cb1453e230359872c514387c45661cb156a18def88acc3a00f258a29c0188c0d653c8a3f3623035990ac55a8a7c4606b30e58a288cf88c0dea00b1451bdf1181b4c3962864038031181872c514616c4566690e58a2900e00c0d661cb14500db117cb2d661cb1453e570359872c514517c45668d0e58a290cf88c0c921cb145219f3181acc3a16b1453e2303598bc39628a7cae06b30e85ac514f88c0dbe1ca74da29f11597dbc996b1453e230359912c5146b7
  | 6, 17 => 0xc4606970e7dac514f88acc39f6f2589bdf1181acc39628a423803115cacc3914366c4606b30e75a28fef88c0c961cb1451bdf1181acb2d628a1b3e23036f873a14e8a7c46061cb1451bcc2f88c0d6a1cfb58a29f1181accaa1cb1453e230359873dd626f7c45666923872c514f88c0d661cb14e229f1181ab43962aa453e23035697439628a7c4606f559873ecdef88c0d661cb1450c1f1159873c9628a37be43035987279146f7c4606b30e5eac514f88c0d6644b156a29c0188c0ac4a21605b623037a58a9d3c8a700622690e58a2816d88c0d65b0cb58a29f1181b6d661c9e4538031781acc39628a6c4606c93a58a28f2e00c4606b3325894580190acc39628a02362303598726d146f7
  | 6, 18 => 0xc4606b30e7da00def88c0d6664b1451ddf1181b7c39628a26be230359873dd146f7c9e06b30e85ac514f88c0d66929e4ea29c01a6c0d661cb14530033759872c514866c4606b33a589e4d6f88c0c3a00b1451fdf1181accc962ad453e230359872c52c8a7c4e06b30e7dac514fa0c0d661cff58a29f2181acc39628a32be23035958a28f2487c4566690e58a286cf88c2d661cfb589bdf1181acc39d08a37be6f0359872c514807c8606b30e7dac514f94c0d661cb145219c0188c0d65628a25362303598f2c5146f7cae061cb153a2900fa0c0d661cb14f229c0188872286c0b0236430359872c514867c4606b30e52a28def88c0d66870e58a29c0195acc39628a02366eb30e58ab514867
  | 6, 19 => 0x606b30e58a2802d88acc39e4b145145f1181acc39628a29b8031181acc39142f6cbe06b30e58a290ae00c46061cfb3782db1159873c9628a0fbe470359872c514777c45661d0b792c514f88c0d661cb14a229f2781acd621cb1453e230359ab439d68a7c46065d0e58a2900f88c0d65d0c758a29f2b81acc39f6b1453e22b30e58ab514357c4606b32258a18def88c0d661cc358a29f1181acc39f6c24538032781acac53c8a6c4606d30e58a00fee00c8616b30e58a29b1159873ede48a37be230359872c514767c6606b30e58a28a2f88c0dea00b145145f1181acc39628a043e230359873dd0c6f7cae06b30e58a290ce00cde061cb14502db1181acc39628a1638034181acc3914366
  | 6, 20 => 0xc4606b30e602c514f88c0d6664b1451bdf1181acc39d88a37be230359872c514477c4606b30e58a2826f88c0d661ca545145f1181acc721cb1453e230359872c514727c4606b30e7ba28dce00c46061cdf58a29b3781acc39628a1b3e230359872f1628a7c4606b30e58a8114f88acd261cf258a29f4981bc5661cb1453e2303599743962777006470359872c514d88c0d65b0b14f1e5f2185acc39628a37be230359a3ac53c8a7c45665d28872c514f90c0dfeb30e58a29f118192c39628a28be23035991439f66f700622b30e58a28c6c00c4606250e450d9b1181acb1d62a7453e230b59873ed146f7c4606b30e58a28d0f88c0d8a1caa451bdf1181acc39628a123e23036f87381628a7
  | 6, 21 => 0x63f0359872c514d88c0d66930e7ba29c0188c0d65629f453623035985c1d628a7c4606b30e58a2846f88c0d6596b1451e5f3181acc39629e453e2303599d37562797c4606f50058a290cf88c0d661cc24f229c018892c39628a023623035985c15628a7006430359872286cd88c0d6664b145155f1181acc396291453e230359802c5142d7cde06b30e58a286ef88c0d662b0e58a29c0188accd21cb128b6230369872c51431700623030e58a28e2d88acc39628a3798df1f81acc3962ad453e230359873ecde367c4606b30e752c514fa4c0d661cb14f229f2181acc39629e453e230359a3c393c8a7c4606b30e552a114e00c45ea00b145011b2381acc3a00b1453e230359872e9146f7
  | 6, 22 => 0xc4606ad0e702c514f88c0d661d0258a29f11599a43962ad4538031181bd2c5141b6c46064b0e58a290cf88c0d661cfb379b1c0188acca21cb1453643037aacc39628a7006570359992c514c00cae06b30e450d9b1181acc397cb1453e230359872c5142a7c45deb30e58a290cf88c0d661cb658a29f1181a74961cb1453e230359a4c1d628a7c4606b33e872c514f88acc39e4b145219f1181acc39146f21be23036458a7914797c4616b30e4f228def88c0d66930558a29f1159a9439f6b1453e22b959872c514367c45661cb145218a0e00c45661c511b011b3781acc39628a443e93035987435628a7c4606ad0e58a289ae00d05661cb145219b1181bd401f6b14538031181b7a9d14166
  | 6, 23 => 0xc4606b30e58a2880f88c0d661cb145199f118187401d8b1453e230359872fd628a7c4606b30e792c4def88c0d661cb145069c0188c0d761c8a18b6230359872ed628a7c4606df0e53a28f2f88c0d65bacb58a29f1159873d162ad4338031159873dd5a8a6c4606b30e5c2c514f88c0d66a10e58a29f1181bc55a00b1453e230b59872c514657d0606b30e58a286cf88acc39a8b14f229f1181acc39628a253e230359872c5141e7006230359871bc3ed88c0dea00b14506df11599443a00b1453e23037dacc39628a7c4606e15965ac514e00cde06b30e58945b1181accc9628a28be230359872c514227c4606b32e8728914f88c0c961cfb58a29f1181acc39b09e37be3f0359872c5146f7
  | 6, 24 => 0xc4606b30e58a28daf88c0d661cb14c229f1181accc9628a4338031181acc39448a6c4606b30e56228dee00c4605c0cb58a29b1181acc39f6ad37b8031181bd40114366c4606d90e58a9d14f88c0d66770e58a29f1181acc39628a2a3e230359872c51442700693030e58a2816d88c0d6596b145059f1181acc3962ab453e7b035987401628a7c4606f5007fac514f88c0d661f0e58a29c0188acc39e8b143300310b14505816046c4606b30e60ac514f88accd21cb1451bdc0188accc9628a023622b30e7a3c9628a7c4606b30e58a2850e00cf606b30e58a29b1f81acc39628a373e4f0359872c53c8a7c4606b30e58a281cf88c0dbeb30e52a29f1181acc39628a2738031181bbc01628a6
  | 6, 25 => 0x6230359a0c39368a7c45eab30e792c514f88c0d661cb14d229f1181acc39628a2ebe230359872c5208a7c4606f541802c514f88c0d661d007d9bdf3781acc39628a37be22b30e58a28ca637c4606b33a65ac514f88c0dea00b14da29f1181b7d121ca7453e430359872c514367c4606b3494f22816f88c0d661cb145055f3781acc3a00b1453e230359873ede46f7c4606b30e8028914e00c45661cf2450d9b1181accc9f6b14538031181bd2c5368a6
  | 7, 0 => 0xc4606b30e7bac514868c4606f159ab439628a8c4606b30e7dac514808c4606b30e58a28de6b80062303598727914367c4606b30e58a290c808c4606b30e58ab54c8a800622b30e58a2816047c4606b30e58a28a2488c4606b349872c51436800623035985c01628a70062303598732d628a7c4606d359a4c39628a800003110e58a2816046006230359872c4de517c4606b30e58a286c358c4606b30e58a28f277800622b30e58a9d14047c4606b33a872c514368c4606b30e58a28a2368c4606d3599d439628a8c4606d359872c514518c4606b30e85ac514368006230359872c5146b7c4606b30e58ab514798c4606d3598742d628a800623035958a3d1416700623035958a28de1670062303598740162517c4606b32e87401628a800622b30e58a2900047c4606c559872c5146f8
  | 7, 1 => 0xc4606b30e58a28f2788c4606b30e58ab5146f8c4606b356873fd628a8c4606b30e7dac5140b8c4606b30e58a79368a8c4606b30e58a28a2438c4606b30e6eac514798006230377acc39628a7c4606b30e58a28f26f80062303597db2d628a7c4606b30e802c514778c4606b30e58a290c0b800622b30e58a286c047006230359873c9628a700623030e7dac5140b7006230359872c54c8a7c4606b356872c53c8a800622d359872c514047006230359872c5588a7006230359872c514507c4606b356872c5147f8006230359872c4a24d7c4606b30e802c55a8a8c4606b30e7dac54e8a800623030e58a290c0b7006230359872c4a2167000034181acc39628a6c4606b30e58a286c298006230359872c514777c4606b30e802c514798c4606b30e58a9d14868006230359a4c01628a7
  | 7, 2 => 0x32181acc39628a6006230359872c5144d7006230359872c514557c4606b30e58a9d3c8a80062303599d42d628a7c4606b30e58ab5146e8c4606b30e58a79143f8c4606b30e58a7914808c4606b30e802c5146f8006230359a4c3962517006230359873ed626f7006230359872c514787c4606b30e58ab514168006230359872c50c6f700623035eacc3962517c4606b30e7dac51436800623035987375628a7006230359872c51e8a70062303599d43962517c4606d359873ed628a8006230359872c52e8a700623037aacc3914367c4606b30e58a290c3680062303598742d62517c4606d359872c514868000031181b4c3962806006230359ab4391436700623035958a28a21670062303598c43914367006230366acc39628a700623035985ac51416700623036f872c54e8a7
  | 7, 3 => 0x6230359872c5143a7c4606d359872c53c8a8006230359872286c0b7c4606b355873ed628a8006230359872c5141f7006230356872c54e8a7c4606cf59872c514868c4606d559872c53c8a8000031181872286c0b6006430359872c5146f7000031181acd253c8a6c4606b349872c55a8a8c4606b30e58a28a2508c4606b30e6c2c53c8a8000032b81acc39628a6c4606b30e58a28de16800623036dacc39628a700623036cacc39628a7006230359873ed146f70068303598742d628a7c4606b33a872c55a8a800003118187381628a600623035958a7914797c4606b30e58ab514518000031159872c4a2046c4606b30e58a79140b8006230359992c514807006230359872c5146e70062303598722900367c4606b30e58a28f251800623030e58a79140b7c4606b30e85ac514798
  | 7, 4 => 0x623030e58a29000b700623035958a791416700622b30e802c514047c4606b30e58a28a2168c4606b30e58a9d14808c4606b30e7dac55a8a8c4606f559872c514368006230359872c51452700623035987279146f70062303598730962517c4606b30e7db2d628a8c4606b349872c5146f8c4606b318872c514368c4606b30e58a28f25c8006230359872c5142970064f0359872c514797c4606b33a872c5146f8c4606b30e58a28de518c4606b30e85ac5146f8006230369acc391436700623036facac514167c4606b30e802c514518006230359873ed62517c4606b30e85c01628a8c4606dd59872c55a8a8006230359872c51435700623037a872c54e8a700622b356872c514867006230359872c50c517c4606b356872c54e8a8c4606b30e58a7914368c4606b30e58a28de6e8
  | 7, 5 => 0x623035987309628a7c4606b30e58a28de658c4606b349872c514518c4606b30e58a290c788c4606b30e7dac5146f8c4606b356872c5140c8c4606b30e7a2c55a8a8006230359ab2c5141670062303599a439628a7000031181acc38a2366000031181acc394a8a6c4606b30e58a290c6f8c4606bd59872c51451800623035992c39628a7c4606b30e58a2900368c4606b30e58a79146b8c4606b30e85ac514518c4606b30e803ed628a800003118192c39628a6006230369872c514807c4606b30e802c514868006230359872c514657006230359872286c2d7000031159873c9628a60062303599e439628a7006230359872c53c517c4606df59872c514798c4606b30e7dbc9628a800622b30e58a28de047006230359872c514837006230359872c514177000031181bd401628a6
  | 7, 6 => 0x6230359872c500517000031181accc9628a6c4606b30e7dac5141f8c4606b30e85bed628a8c4606b30e803fd628a8c4606b30e58a290c518c4606df59872c514168c4606b356872c514798006230359912c5146f7c4606b30e802c53c8a8006230359873fd628a700623035958a2900167c4606b30e85ac53a8a800623030e59ac5140b700622b349872c514047006230310872c5140b7c4606b3358742d628a8006230359872b514367c4606b30e58a29006c8c4606b30e58a290c6e800622b30e58a28a2047000031181acc89628a6006230b59872c5146f7006230359873d1628a700623037aacc3962517c4606b30e802c5141b8c4606b30e58a286c0b8c4606b30e58ab53c8a8006230359872c51485700623030e58a286c0b7c4606b332872c514808006230359872c5141b7
  | 7, 7 => 0xc4606b30e58a7914518c4606b30e58a28f20b8006230359873a1628a700623030e58ab5140b700622b30e58ab514867c4606f559872c5146f8006230359872c4a2367006230359872c54a8a7c4606b30e58a290c528c4606b34187401628a800622b30e7dac514047c4606df59a4c39628a8c4606b30e58a2900798c4606b30e802c5368a8006230359a0c39628a7c4606b30e612c514518006230369acac514167c4606b30e58a286c2d800623035987228de367006230359872c5368a7c4606df598742d628a80062303598725d14367000031181872c4a20b6c4606b349873ed628a8006230359874011436700623035958a282c0b7c4606b349872c514868c4606b3478742d628a800003118158a282c0b6c4606b30e58a79146f8c4606b30e7dac514518c4606f559872c55a8a8
  | 7, 8 => 0xc4606df59872c53c8a8006230359872c55a517006230359873ed14367006230359872c514437006230359872290c36700622f559872c514047000033781acc39628a6c4606b30e58a28de368c4606b30e58a282c0b8006230359872c514377c4606b30e58a5d143680066f0359872c55a8a7000031159872286c046c4606b30e802c514368006230359872286c297c4606b30e58ab514378006230359872e9628a7c4606f559872c5145180000311599a439628a6006230359a4c3914367006230359872c4a243700623030e802c5140b7c4606b30e58ab514368006230359872286c35700623035987228a2367c4606d359872c51479800622b30e7dbc9628a7006230359873dd628a7c4606b30e7dac51486800623030e802c514807c4606b30e58a9d4c8a8c4606b356872c514168
  | 7, 9 => 0xc4606f559873ed628a800623035997439628a7c4606f559872c514868006230359872c4a2507000031181acc39f66f6006230359872c5142d7c4606d359872c514168
  | 8, 0 => 0x188c0d661cb128b6230359872c51436700623030e58a2816d88c0deab30e58a29c0188c0d661c8a1b36230359872c53c8a7c4606b30e7dac514f88c0d661cb145219c0188acc39628a0236230359a4c39628a7c4606b33a872c514f88c0d661cb145145f1181acc3a16b1453e230359872c514167c4606b30e58a28def88c0d661d0058a29f1181acc3962ad453e230359872c514797
  | 9, 0 => 0x31181acc39628a6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xbda92b0bb75da46fb2449aad750c9e547433077b655913fb5949463653c7182e4ac5a9574544374d260d6b5a1434886103de4866
  | 4, 0 => 0x8384bc75815f22697fc662d77e9010bc7d06b09a7ce08e637c1f609278869321783454dd762a09487304d047723bbccd72221dc070bad0346af0c0eb6a1a3b8367adaf346127048d5fce15065f434be15d218f535c29aa3259c1d9d753718278524f822d510bd6ec4be0abcc4b52fdd84a6bd58b47ba9e1d44a0dc163e2c5e723925275a3708c7ef37053112360362fb32f206082fa615982f9f25862c3abed92a4f4a1b280d2f6a21f5067f1f5846c31ca94b661bddffa01b9354001a73366917120b9812fff4500fbd442b0c58c9520b5c4ea50a5098920971bd8f089afcf2070f2e0806449d5c05db10660510c80904d4ddb50364f1b801433bd40076708d
  | 4, 1 => 0xfc607c46ee7acd42e805ad8ee7ad9cf5e6f810e9e2d8a154dee1d8d4d98376aed54ba422ce7a2058cd73a8e9cc6ad971c46c29e5c3158ffac2343d03bd7bba76bad3fe0bb981427aad7174b5a813128fa37126d8a117906b9dc0796d9bddc21d9b8a9fa2990b8cab950ea15a946878bc939d2e19928948ad9110c1df90fd945b8c1908b88aa2b7b389d0f2298787d17c
  | 5, 0 => 0x129aa84c11e94fd011a29ef1115334561149655d114845821147373210f659f210ccdddb10bbdf6710b4e6191077dc8f0fe761e00fc46f590fb502550f63f7230eb523eb0e291e870e17dd800dfa28d80d79cd210d7667ff0bc00cde0b37c2fc0b1e2ed80b15f2a30ace11740a81afaa0a77ae4109e8f71309dc28b609a3810a08ef112308336cfc07f4f5f507c1150d07a71213077d6629077b4bd50764b3d106c5272906b7acba068b3eec06801c63064db68805948099056f2f07052ad6a8047313bd041286d103ecfd9a03a9c1590357ddd303481ac60346e9c1031a669902b3eb0202a4a4000283da7b0217ba6801ee057300c1ff280095fc0b00509293
  | 5, 1 => 0x27f8274727a68198279e270427748d27271be0e52690af0225ecb1a225454d0e24f4e0a924cafb4d24bfb1be24ab1ba12407a64223cfb9e7233365ee2123e28521238e04210f3cf8210ef38c20bb0647208b4e3c207f1041203d9c771ff4e9e61fcfee441fc3db041ee896a91ea1702c1e8acf541e6906481e40e8a41df415121df23ee11d2641141cfe98051cabbc351c2d43f21c1cc1cc1bb09e7e1b253df31ad9a9471a8775b61a534e78195b10f7190a2cfb18d9d7f3187dd67d184b1db817d49b5e17b1660e1785e5a217120b9816a5995816231e6e15e63b2114fc195714d2e99c1462b3d41435e70513571db813196db512dce94d12d25ad912ae577b
  | 5, 2 => 0x3f0e302b3efbbea43ed70d9c3e59ebe83de0f7c43d6e68653d4ac9a63c6cc5233c61a96b3bde4af23ae008953a159e933a0c68cf39fcb04c39c9392b399e4969394fe5513949d40139303fdd38e70eae386a1d9f38363d903835bdef37346c9036a7cd8c362fd2a5360352d7339b979d33944060334bdab433265af332c59de832ae4dd0327785f5326c487d320318de31977b1230efbc2230cf120f30b0ede030581d22303ac9953020130d2fdbeaeb2f370a172f35e7c72f3104472f256cb92f09242f2ef36cdf2eb7286e2ead48102d54197d2d45f6f62d332ec62ce0ec1e2c11cb2c2c095ccb2b70f34d2b6e4a182ac592b02a808ec12a4cf403280d2f6a
  | 5, 3 => 0x53dbaf1c53b17c8f539a1e985355d740532f39e45317123052b6c34352a778e351c59170518ba742512b41c650e85b4f500a0f4b4f8d63eb4f8b138a4f1491e44ea337024e9b20754e8b5cdd4d67daeb4d58d7dd4d14f2f94cee94064c99e6784c5940584c3817924af532024a45dec04a10179449935364497ce861491ebacf490e847448b77d51483aeed847635c624754c46a4663e35f461b30ce45b872f744f8ebb444d14cae44bf5c8344acfe49448ea58a448e5626441759394402068643da9acb43d9205043501e1143108f224284073e4276834541e01594416168a84157076d410f173740b3042440a289274099bec4402fadea3f3fad7e3f0eeb79
  | 5, 4 => 0x6c63467e6ba7d4376b67f7656b5081fa6a9994f96a4d8e596a242f5869f83ed2697b3e19696a8c37688ff5c06888b66f679ee19a67825253673aa0dd67311eb965e1126c65c9aae165bc767564e4bc4a648b4da0647f2e7f646e0415641ae94863b1e715627098db623146ab620c9c2361e75c5f61d7c5b061912e2561680ef0615a64c56085abb1606d2a03601fc19f5f240c6d5f160ede5e6022b15d6d3c8e5d40adc25cdd631a5ccd06615ca27b695bf2461d5bcc8e5b5b763a8f5b563df35b4a0b795b14b2c15af2fd235adbb9145a1a5ed259547bd2593682b4590a9229581480b15802d4a55787e1ad5716d4375632bd2954d62ea7547aba6154252cd8
  | 5, 5 => 0x82905562827b27b3823d4e0a8203013f811a1f62810ef967800b2a917f79fe187f64554b7f4bfaa97e4d369a7dfe0a137d69de517d475bb87cd3aae67c9d6de27bffbc0f7bf1a1397ba987b17b94b8cb7b3a7b757ac935b47a5aee7179f7e4c379bef17079a4e0f879a3b8f2793b2abc7906b58478d1397a78ab6c1878117cce78026db577c1f372779f680276c4ceb37666556a7620db0d75ac656d74f9ac7774c1bca474bd3ae4747fca6273733853734d7b81732fc01072c07aaf72b45ef9725e5e707215e31d71962d60713330967019fa446fed50cc6fe0cf0b6f809bcc6f21a4456e3e8f336de935e76d69e9b56d61c9de6d61bfea6d45f9056c73c9ba
  | 5, 6 => 0x9fbd7e2a9e45550c9e39716a9d95db1a9d3969f39cd23f689b6908329a8655ab99fe8b0b99e65d6c99b9e53c9977a4ed99584c5d98f8bd0d98b8ae1698b69c2c9876de9697e327c1976e74a3974e78079659004b95d3eada95ca89e99519c02b93f006df93e0fcfa93798b9291cd05fd91c61ec091302e5590f4bff090dfa40d90b0adff9077f31b8fc20a288f73689f8e91a9ca8dc885e58d6e0e5d8d60dc5e8c91ca318c7c25a08b7abb3c8aeab6498a7cd17a8a3de6ca8a0ecf8f89f1f69588dbdbfe87d12f35872b4708871f6c4685b85eb6859b94f6858ab0ad8574e6fb855f662d84b0932a8472cd038440d9728333b315831f4bd282f4724882c8cdc2
  | 5, 7 => 0xcb4df2b2cb1da61fcaa3f208caa0668bca89aeb6ca638218c9d2842cc8434543c7f9ecadc7946d24c6a0be52c5cc0201c266124ac1454fd9c1223869c0df8d52c05e5252bf21eeb7bf16311bbe39d509bd09491ebc7565c1bb5c4869bb1df32ebab214f3ba598a08ba164dc7b9585636b8a657d8b86bd0f4b78be06eb735ae94b7028879b6be0292b4941d49b4421c25b0fd1e0db0e567e4b0440d29b004698caf7485feaddbc4ecad130ab0ad0314adac56b8fdac26b7b6abf34e49a9a893caa852e6b9a6e9bd2da67c2617a5d09b6ca5b30df6a572ddc0a4cbe9a6a465f718a4635848a35e1e98a29e05bba259da99a25422a0a200f9d9a19d52dca0b734d5
  | 5, 8 => 0xfc680bf6f96df2c1f80e188ff57f4d9ef56ceb8ff29d65bff13cd3f3f0c155d4f0509b46efb2ce21ef55377aee4e6b93ee475aabeb2c985beb1194eaea546bfbea085b31e952c33ee7cb6f61e799c8dce7572e3de57559ecde449e36dcedb7c1dcd66f1ddc126e63db67c8e1da82d57fda80a240d90458a8d6447a32d5080185d4546fd0d34e6026d23ddff2d1461cfccf2f4608cf1f6ed1cd7bfd94cd75a4a9cc095284
  | 6, 0 => 0xec9b4260e95af230e8ebca10e7717d30e17e3670de668c30dc7be2e0dba52830cc156310cc115400c467d0c0c1299360b65e1a40b5a98150b55e3940b441eb00b1bb9290afadf380ace11740a2e68940a0eda100961f82509270ac008e594290891f74408760a3b08618dc8085ce2c8080896a6078e146e0779b4ac076a25a5073b18cf06d2481d06cbf41006ad585906837bb3062de9eb05d991e905942250055af74805539603050cf81604608c3c044ee1a903ea51f60346b33702d4dd9e0246673c0216c5ec020cab65020845c701b5b6d60175341e016c0de50169b4910148b4bf012d29a400dd748800b4fc3d00874c0100753cb90062f8540044488f
  | 6, 1 => 0x1932e17318c5c72e1897ecf4187b230d1873adc018550252181ec96e18193883180d31211800310a17f93be717ce32a3178522f717817e621763ecdf17386ad817024bf616d9398116665a5516231e6e1608e93415fbf72b159b363e157167f5156bcb71151ad20514cc971f14c89e74140d2c2d1386afe113708131136512a11304f53f12ff18be12f8fe4d12b530be129ce0e3127ecb831229db8112253c0c11eebb1311abe68611a42dc2117a180d11787b4311542271115334561145ffea11429fec110700a610ed9fd910cf376110c6f70c10a39ce11083a045106c4312104de2620ff552570fbd8ce60fad6d400fa472bd0f0bbc5f0efbc52a0ef282ad
  | 6, 2 => 0x254231c72532f3b4250bf41124718af62465cc4c245976ca2407bdc123e66a6523c0adbc23aa37b323a8ad9023901d3e238b7911236a7c392358c04c2356d48d233d0d1f22f4d8c222bf08a22256ef1822356bfc220910e8217dbbab216b4034212255ea2112a0d520e130ff209463661ff4e9e61fe08c301fba277d1fa1c28c1f49b5f01eef333f1ec204f21e9c322f1e77e7981e0a579e1daa9b0f1da8bcdb1d1d679e1cf398361ce55ee91cdc4c6c1cb045581c390add1c01a5aa1bafd34b1b8218411b7f7a681b2af0121b2a8a9a1b141fe01a74fe101a6fb34a1a11eb5719fdcffa19eadac419eabc1d19b2325419922fe519727abd1955eba419484ac0
  | 6, 3 => 0x33992bd23398b108337276613366eb08332ddd82330316b6324c55da322534ab312d40233111f316310470ad30f1051530581d22303ac9953039d519301a6ed830154b013000e8b22fa0f44b2f5f38092e5704922e367f8f2dd6b0cf2d9fdda52d8d465c2d8814f12d2967662cf19c8e2ce31bcf2cbabec72ca5790d2c8e995b2b5b83632b4b3f0b2b3579442b0040692af04a6e2ae9c8062ace910e2aae94722a9004e82a7fe1512a4aa90a29e73e5629822e14292a1f9a292712a528f7de4928ab09e928533fa428383083282d69fb27f43d7c27ebcd1e27ba632c274c7df22731a88e2701687226d1500626c1c8ee2683424026791d8e257ff340256281eb
  | 6, 4 => 0x42c8197341a0075c4152238d408aa3ca407a43df404e5c88404bb28c3fc5ae1e3fa578803f7d19933f40c0c03f3c31e13efbbea43ed0534f3eb239553e6fd2953e35e5443e1ffe4f3e0838e63db9a9733db369d33d9913b83d8a85de3d4fb60d3d25a7a03c93ff3e3c3792463c0f1fc53c017c903bf0df913bdcb84f3bad88633b82e3973b28b23c3ac43f743ac1ccbe3a82ca793a00640039f6156338a033f5385fe69a38363d903805b25f37f8218437891c1a3716ff5f370c02983704516536f543e736ddef1d369a09a23685e2b7368588b835e1a42d35bd9ff535bd53bc35b61bbd356c88b734e0aa1334b1ec633406c0a23402674433e211a433ca83d2
  | 6, 5 => 0x50ddf3f050cded7f50b5a32c50924482508fb8024febec7d4fd69daf4f4e40604f1538dc4ebccfb14eacf63d4e10059a4dfe40b64dd9b7b74cf91a864cf7ec014ceab7954c3f6e3b4b92c82b4b492a684b48a25e4af532024a9f1d6b4a58bbf14a3699d849b769c5491c925f49048c1548e639a848dfd0ae48d3fdd1483aeed84802f54747e09f4747dc115f47ac7c42479476a84778c2d94752118546bd01f546ba61bc466e2ce54645e001463aa439462459b645b6244845afe12845a9f50945881480457ff03a454eff004539d97c45071fa344c9d95144a43808448a4bd4446d82c84405cc8d43d6b59243905b2c43200f29430e35ca42ebada142e5d972
  | 6, 6 => 0x605c71f3601fc19f600b9b465fee81395f8e88575f870b415f6121055e5c12065dddc3c05dd707425d6d6d395d5647075d234fb25d211eb95bee75f05bdc5f8d5bd132765bbf6d925b99a1915b7fe9345b6287b35a73aaed5a7021ac5a4087d75a1dd5b159ffb6a45985b0bd58c48f71588ace5b5845e91b583451af583113b758237c9b58006d2557ddc28857b3a227579abf165792cea0561d504e555afe645554f83155115bc7551013ef54eeafa254e2221154d2fbd354a1c54254925e5253e1d8c253c606d353c1dc2653b2f81d533ab19652f18f5f52b68628527683705270ec35526e6654525e94c35252220451fdbd2b51e445d851c7d619516c30bb
  | 6, 7 => 0x701035d67007f1cc6ffefab66f24a92a6f185d416f04ef936f00bd326ea593276e91aea26e4ff6ed6e32f2396dcaae4a6dbadc1e6d3ee93f6d2f86e16d1eeca36cff196b6bd5f27e6b6bf2b36b4b79816b2be4d46a7d88ac6a095bf8695ea12f694d21b76941161068defb32689bcf7b68748ac968427ea368080378680468b667f72bc067c62b446799c94567981341675c2d09673c306d66b8c54966b0db30669588396634bc93661e910c658bf601658215a36546d4956545adec64dabdb764d4e21164a8ddb26492b983645394246422a43963c9659d631a988e626d04c961fa8f3b6187542a61350ae860f94cc960effe3760e58a0860bbff6a6068bc88
  | 6, 8 => 0x849bc38383dfa68383a3a158837f02f4837b67ac836eb40b835133ed832f67db832e0deb8205851e81f1f370812ccc2b80f517b780eb716080de912780b1c458806ccb917fa1b7f57f0fbc6b7ea9d99d7e94219f7e0363d37d994e3e7d5656737cefbd337ccc39e87c3c3d877becec457be106af7bc8017d7bb8a83d7b7fbeb57b7589457b42bca67b0a0bef7aa0764f7a59093f7a48bc6b79973bb27908f79978ddbfcf78da7a1278618aa3784e6780777a8a647766cf6a7721b721771a24e8763ff35176147b1175c2c27875ac656d74729a3173a7c82573a6e75e73292a3f72b3bb527247965c71e53c477194cae3714d312070fbc8a37037ceb97024b2e4
  | 6, 9 => 0x9f65b68b9f47574b9f0ce6cb9e37b6179dcf997c9db87ca19d83c31d9d6f4d7a9d6b5e2c9b6ca14d9a88e09b99c1d44999acd14b99866aab98f7704298a3421b987e44299868539b9863841d98473e8597b6d5fa9791b44896f28e21969a231796983e90964c15f19617fcd295c968c095b13b2195ad3bb39579b3d89549c543953b599f94ef8a3f94e6c5f9943fb3c9938d73ad93184c359304022192c19e0d91cf23a3915e22f29156da879009414b8f8905f18f06c9cb8e37ab9a8e35bc018e131dff8e034c6e8db35ded8d3018b18c7f21338beedca38b7abb3c8af9fa6b89e618e989ac68c6893f5f968938ec1288f02615888bb03d8830f74c87521b2c
  | 6, 10 => 0xbb1943d5bae5601cbab4d95eba3d3c19ba1c0538b9f0cb6db9dd4300b908468bb8d426d3b8b14bb4b8ae1bf8b87d3600b86a4547b7bf330fb6cae218b4f84347b39cb52eb26b9edbb1fd5cf4b0f3159bb0bee63cafdb8317afa9c0f4aedbdd6dae16de20acece566accce8caac8b5d98abe40fa5ab53e2feab1edc20aaf9e617aa6c85b0aa4805e6a9c8efe3a9b2bdc6a9396048a927c0f5a8abf1dfa81251e7a7c62a1da6f448a7a6d09c7fa5e0c169a5be6deda5b568bea5ac4c92a56f1b36a54620a3a5407aeba5135cc6a4f1d962a4b1f247a4023d8ca3a64eeba35dfd80a259da99a25466d9a18e8958a116340ca0acecc0a053d228a0071ddf9f74a539
  | 6, 11 => 0xdaad8765da8f73e2d9fd1cded9f4b44ad9910ab4d94864efd7e1f836d75f766fd62794c3d624bde5d5f34caed2159ad8d1d149a2d1b9e602d0fb0bd2d0f1cda0d0ee7ceed03085b6ceb8f71dcd85e131cc329e1ccc2d8effcba4bd7ecb6b04ddcaf107eecabadb74ca7fa0c6ca4b8e67ca1288a1c97494eec8a4aaffc89aec53c7f217e2c7d51fe9c78c35fec654d382c62e5fcdc622c40fc5cc0201c59feb16c51ea6e7c4e29456c473535bc407199cc36a6c1dc337cf12c2deca23c28746abc202db82c1cf682dc19a11dbc171bf0cc163fba3c0c74092bfeb3d98bf23ba9fbf0a6e7bbe4cff57bdc97821bd7439dcbd6438a2bcdf7e7cbc1a5bf4bbfca096
  | 6, 12 => 0xff567200fe366731fce6de2bfc8e217afba4d20cf9eb2e5cf99d33caf93adfddf799ee61f67e6768f51e0313f45d2b14f40efcf2f3ecf1a2f2cecc42f191f2dcf173dc6af10553d8f100c162f04de6c9ef454796eebbd64feeb05011ed07b1a8eb2c985bead5e656ea9874eee854f56ce8058008e6a45730e4f310d1e40c4d23e3bf9d50e30b98c2e3041321e269ac95e20407e4e1c28490e19c2308e162cf8fe158ba94e082381ce07d615ddf876dd3dd887eb5dc2f830bdc2b4c67dc2162a7db857a66db7deabadb6cdf4ddb530e9cdb34e75c
  | 7, 0 => 0x1ff8eaa61f29c2ff1ec323be1e5ac8c61d781eda1d7664661cb9891a1c62056f1c5042801bc1582e1b1985b61b1493a51af012ed1ac7017f1a932b1719bda8e91968c2b9194ada4918f8f583180207cd17c8d98317b1a6071780d5fe17661528174cf5f616e385cb15d717ce15803d5e1540ca3914a7557f141fe00713d971cf12a41736122829e512160815114b1210105f9bcf0ecfd2f40e4e26080d944fd00d763ea00c5657530b8f673d0b780aae0ab11eaf09ccb221099ae9f5086317ae06f7c6d9069f9c3206739b1d05e845e004ce627904430d3c040c4cc103c96992035f17210267141d022acfee02254e5301f1fcf401d64925014f8f1f00ad6a6d
  | 7, 1 => 0x4b43e6224a5f1ad64a45ecda4947acae490d4c924892c277488c74a34868052e467e4f2b4679405046314f9f45cf6f5245bb4b2b457f5975456fe6e145638a34440ba43a43a5067a427c179641b4620d3fecb31c3f7643833f65af193f615ddf3eda51e23ea8905d3e3d3eba3e1fbc343e012c293c87dd603ae0f2ae3aabe44138f797d238b001f23810730937b3dcbf33fb445b32b0395332a636ca3263cfac3072015d304096482f692ff82e41ee062c725ed52c22fad72c110c782bb68be32b028c7a2a9ec77b2a5dda122a11533f2966957729329e1b287056c227f68bb626cb1e1e25816e3825061f36225ce9332227433a220841da2080f01420154fce
  | 7, 2 => 0x8080b2677fd959a87ef835917e8342467e20cf417df458967da285497d1f7a347c34a6717b8beeec7b6e7d977ada9a207ac8abc179b4a93c79a5e3d4779eba8a76ae2aff7677e24075ed0b8d74390d817331ad1f7257b12a71d07120718e13ed71433f0a6fee926f6eccfbb86e4e8ae06d5a564b69c1c48a689a233d6892d293688283086878f6cd65b1694a659b251465556d19652fa3e264d755c66407c9b362c9df2d5f82567c5eff940f5ec09ab15dcbfae55c3a874c5a68d83e5967260e58ddde7b5852893e5676901f55fc775354a2078b50a99c3d4fa0cad84ecda31e4e4222c64d4bb28e4cbf415c4c9bd86f4c5a95b74c5a60264c04537a4ba164b2
  | 7, 3 => 0xbea631b8bc8a3c05bbd66d1abb9c1ed5b8b0812fb7419924b730a697b7133542b4491df3b448b4a8b360372eb13d53e9b0457b54af7b895fae6ff92bae39f5c5ae15d251ad7528cbaa0bf355a9a2cde2a8f34957a8d942eca60d45cba4c67b94a2630654a25f47d8a1804673a0380e8a9e97aa299e6e96d89e586a219e506dc59d9022c99cc65d689c94d5f39c7c71029c200adc9b12350097e0436c974a6e6196f48f3296c5a9d796474f5f961a872795dbe43794b71df09400029e930631e292ecc6f8911ac7f690ecca768e6110748d91f12b8972e6b4893362568912082a88c194bb868b154b85eaa485857d6b79844d2d3c822306d6817b7a9b80b259ce
  | 7, 4 => 0xfd477a07fbfd8da8fa0144e6f703abe2f3c4784df25dc3abf1540e32f0eb5010f0a9be96f011d438efbd2108eccb9f17ec810111ebb9375fe5b0ab00e59d83b9e4fb1b31e47dfa97e049b47edf4b5b42de07bdffd9db85b3d98b9850d91cf544d7793404d2fbb8dfd0b19fa8cebec51dcce45d33ccbf7fa1ccbe6003ca438e35c840c67ec5159d4ec262c2f6c0e07b03c09f9c82c084974ec05db615
  | 8, 0 => 0xfc194177d82f0282c70ba1b6a9bff0a69c8a4ad790ecee5a709f26c36d58f1a25fd8adcd513ef2334b5c35fd4ad0e0c048f4e7a137e1e1b62a9945e022f058df11a81a810ece9a02
  | 9, 0 => 0x1d179d62
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x7ae544863e2aed03
  | 4, 0 => 0xf56ceb8fdb385e9acd75a4a9c54f8ed7b85d48e9ac26b7b6a8329b75a6411781a14d21c196daefd1873ef34c82c8cdc27d475bb879b5fb5078ee695f6f35927d6ad08d7d64a7c6db61675a133c6cc52339603f1530efbc2230cf120f2fad05032b6e4a1829fa6c6d22c02ed11f53420f1e59ebb7167a85e811d36e7910ccdddb10bb76ef05f96655058f249403cbc5d3
  | 5, 0 => 0x103787c20fe849af0fa472bd0f30472b0ed9cff40eabfbb40df6b75c0deced1a0d1ca9410cc8e1a20cb9aa5d0bb5df750b7ef6a70b641b4c0b0017b10ae4d4ce0a97aadd0a92f58c0a297f8209eb2e7209e6cdad09d386eb09b773e909ad410f099f8bb70990659e097abb9508f3b72e08e9355b08a7922a089aa1a50883b72a07efbf7707b1e46c075e545f075541fa0702845806c1435806a9dccf06992ee7065582d206015f2405959825055f632805539603054ced0205469d910537696d04dc83d104c2890004aefdd2040c557f03d622ed03d1b3df039c2f24034dc6ee024e449801f342fc01c0ce1f01286ac5010b50bc00dd748800c0ed8c00708f2f
  | 5, 1 => 0x21c8671121b82ce821a0665c219ece94218c6c3c2108135220ee2b39209beaad1fb50bea1f59ce261f3a7d5b1f1fbf421eb284bd1e7e17261e00caa11d7840a11d77533b1d49bce81d391a251d179d621cfe4c601cdbcc331cd9c2571cc519151cbc66d31c8843d31c38884d1bd731d71b6c96771af1d2ed19b3604b1910448d18dd141218bfc19b1827efc617cecc2e17ca621617bc6dbf163bd5fe1639bb2b15d717ce15d53c3415349559150b3c5714947b8a148b61bd141c8a86140c1fd713cda04113a95d2b1378296612d0f4741291a267124fce91123abd6d12321d3111e1d81f115422711145ffea110d1b7d110824df10bca1cd10a3deb9106c01cd
  | 5, 2 => 0x37f9e94e37f59fec37e191e0369a09a2368e94e33647bf7c35c906cc35576921349ceeb43496afbe346cb51b3468eb6d3461bc9633eb4b4833c99889337ea128334ccf693348026932cc991931869211317c34ce31551279313f23d431168f6b31143a222fe7710d2f420f492eeb0d082ed0eb802e7dfbbd2d9587752d4697122c58b5a52bf7cb892bc300bc2b7e07b62ae472bc2a9a187529ee0d4629e8e40129e73e5627fab77927f39e88276a1e6726d3eb43268e438e26239acb25ee7a7925a8c3cf2589f03925816e38256300b225426c22253d5e352465cc4c23f102a423c7c09a23aa7d2e231dfc6222e1b96422bdee3322ac2b0a2262040d2206421c
  | 5, 3 => 0x4a5353d549af872a4966586148c0c95a48ae90ee48a6846e489e33a8485d0c5e481cd4a7481880ac47df7173478a5732470be61646edb78f467c3065464eb5bf464a8dd846314f9f4610dab445f3749445db68e8458814804570a0a3456fe6e14539d97c45320bd644f308a944e76c1143c0847e434fa3e343200f29430ab4994291b2bf420d9b0442004ef841ac2100418165444105049840544d0c405364e63fc5ae1e3f7643833f5702313f3868783f1176763ee390153e706aec3e2c5ff53dbcc6b13db4ea013d6072a03d3c6e693bb0b4613b6fad583acb61ba3a686f6e39f3d6ed39de992539b88fff38f797d238b9bcc738ab2770386dc346382cf509
  | 5, 4 => 0x6892d2936854f78867d7e5b067c9bd9266d6247d66bd80ab6689dbed662c251465e50b1765caf35465814006657a5e11641f582964198703634e3a0862cad4d661524cff60b9781060a41be35f8709ca5f3454bd5f02b13e5eec729f5dffc2ab5dae0ff45d6cfe385c1a18615b908ac05b3e4e4e5ae24d075aa08f0f5a8b9b2a5a1df7ed59b2e2b3599ff864598866b9595911c2591744a658e1d75158db382b5751e92b5746fad25595883a5551255854c8655e548a9539540cc3b452aa78e55270ec355155bd81512708a7507167554f87f5ad4f1c91cb4ee060944e8b51aa4df7f1454c8322334c81c17b4c1e115e4bc549f94b6a57554ac8367d4a94fd2f
  | 5, 5 => 0x85a5d6c78484183282efe63681bdf82280b663678068d49f803739897facda547fab01047f96776f7ea4b1fe7d7851ed7bf3e35f7becec457bea00827bdf7c1c7bb1b9d87b6e7d977b30a28c7afd7e547a8d5d287a59093f7a249a097a00914479e546cc7919da1178bfd115783a2e62775957517721b72176e5cad676c031e376b044ad75ed0b8d75cbf9ce75af30827578bc287568ea9474c767ce74a327ff74713444743242ba739e59c572e663537231819c720a481072070bd0718e13ed6ffbe31d6f614b846f0987866ca669606c99e9886c63b4376bc6b8706baa8e7a6aeedcc66aa2c40d6a55f8676a0d70566a03236e69fbf07e694d21b768defb32
  | 5, 6 => 0xa7bd7c8aa7abe51ea6f448a7a6b66d9ca4e222b5a475855ea43a33dca42230f6a40a0357a364a00da2b53e279f5baf769e936c199e887b189e3313619e24434d9d75311f9cf0dacf9cc65d689c88825d9bec9c869bb936489b4b798b991b693f98a25e2f97e96adb974d542d96a08b7d960a93a69585d7d49524759f94949c4a945f496594059b439320ec2592d229aa924a1d8c91fb55f691abf43e912f9cf291153fa490eb1c129049b5fe8fea5bc68f6835458f1a35248ea0a40d8e8aba338e4c37c28d1a866e8c8d763f8c84da7d8b37a0368b2afbba8ace49e68972e6b489644ca989350ba9892528b988f7a7b88829032687b5346486875a6c86357a42
  | 5, 7 => 0xebb9375feb7142bbe880ea44e7563e31e6beabcce1ec268ee162cf8fe0267829dfa79f22de5ab0dedd862a16dce94c18d7a01ce1d671697cd60af848d4872803d2fbb8dfd237c01cd2159ad8d1b1d551d020275bcea167f9ce9eb055cb9e3bbacafe103cc77bf6d4c72cef09c47813edc3de2094c3b267a4c37d3cbbc2c78132c27aa094c1472effc1062035c1061ab8c032ac0ebf866700be7375debe63361dbc311449bbd78174badb68cabab4d95eba1b8772b949b13bb91e829cb8d01913b8b8a51fb6c19005b6a6912bb648c9a8b5f1823ab59faec6b504867bb11cb969aec8478aabfff0acab5dc4e1aa37cadda9bbcdeba946d580a9327cf4a846fab5
  | 5, 8 => 0xfd134f5bfcfb767efc067299fb6079defa3fa483f98a66fcf5c43d75f57ab9d4f3c4784df2528cacf0080569ef454796ecd061d0ec43d4b6
  | 6, 0 => 0xa09b3e50a04109409e393d109c730f0098a7a4509872756097437a80908f39908e91e2e08cd7eb108bce1100890563d0886cd18085a0d1c084772a00816d0db07fe2c9a07efbf7707ba634d078739270768622907606041073d815407230db00714966106d813b106d636dd0675f00605f58eec05d2562e0594b94f05725612055757b304e1bbe204be94e304b6033e04942b4d043e13a0042d8e37041bbad903fbed4203f2c59e03dad9ff03c9699203bc160e037b832b02d15be202c6052602b9f730029a2e2c02955ed1027e707702744d12021cc17b02077cce01d115cb01a174fa0187f3b40140517a01135e72007d4ca500748e5900324c560019b970
  | 6, 1 => 0x170ab6ab16d1d7d516989223161b39f815dcd9b215a439bb1580a156154db44a154c8cc21540ca3915215bcc151bc020145d2ed51409e36813d971cf13889a6812fa92cc12d0f47412739963122fd86111dcec3611a81a81119e9f121186169b117b92a9117b6c35113b53571114ebbf109bae60108cf44c1083cfd4100430230fcbce680fa98f5b0f5c34740f59c0f80f2186fe0f1cc3a70edd1eec0ece9a020eabfbb40e90bef70e5900ac0e3705ce0e2fba890de2d11f0dd6da2b0dd3d2550d84b6740cb09b080bbd5b4a0bb75d260b88cc750b780aae0b5b7a7e0b4362ae0afe013b0af3c81c0ab1f5ef0a6794ed0a3bda310a3a60820a2bc0cd0a2776ea
  | 6, 2 => 0x21a55d6b211c0edb21043ec320eb6be720c912ac209beaad20840482201034321fced6831fbffe221f70c0c61f6c5bed1f6c53571ef2a86b1e8cf1931e7e17261e73233d1e696b911e4029771d9105b31d61df341d5e691d1d55b3f81d289b2a1d179d621ccd14551ccb34301cbc66d31ca72cae1c92e8331c8d5b451c2e1ea41c284d921c2536461bfd3d691be3ccf11bdc67e81bc1582e1ba7f18a1b6d8a2d1b08451e1afd04a81ac7017f1a5053551a35ea521a2431f71a14186919d579a419bda8e9199a5cb919661cde195493b01909f9d018ff717d18f8f583185c32c1180a8d0d180207cd17a712eb1796819e1781b9f31772f5931742db20171b6488
  | 6, 3 => 0x2b5a29b52b5205302b4445682b0802ca2b028c7a2a9ec77b2a9945e02a5f252d2a5b6ad52a3ac6fc29b98a292977885229762c31296eb0ac296d5bdb296695772919ed402913daa328f69a2928da9f2228d64b6528c7c32728873c482852efc5280b91ae27ffb5ce27fd6fc8279f81b427912b562769b351272087ee271e424026f10ae42697c70c26745c61266a155425ee7a7925a5be2c24f195cf24b762c424a630e02468cb872460fc4d244dc67b2438181f24378aaa23b2211e2391f6d123879bd1237eb8c4237c38f1236e7e9423303485232f6e262318a24922f058df22dfdb2722b27dd422b130a92278a83d2263b255222750e6222151bd220841da
  | 6, 4 => 0x34332b6c341c87183412241833fb445b33a724cd3366da263366c7cb33602314332e60db330066243283924a328383773245996c322b4d9c320441e131e27200317195003169e4de313aded5311abf4b30ff8bf630e4444430e35eee30a15c22309a0d223067cc6930456ff62fc80c912f730b6a2f65174b2f3e264a2f121dfc2f02a8122ede17722ec95e382ea8f7da2e7dfbbd2e7a47ca2e66a6862e4935312e41ee062e372f4b2e16cd132e0412fb2de1beaa2dae71232d731abb2d7229782d721cad2d4d37812d4689bf2d43e99f2d2521702d0430532cf2a5d82cbe16fd2c7aa0c42c70b6eb2c36d4b12c14eba92bf022f62bef65142b8a668a2b704180
  | 6, 5 => 0x3f56e4533ee7f9ff3ed1d4a13ea129cf3e9d6e233e406d6e3e3deadc3e3d3eba3e1fbc343de1e1293daf779d3d633b623d3bb05c3cc5fcd73c900c013c6c56f63c4d9e4e3c0e4b683c05f42a3bfa8b9f3b7861213b6953523b1fe9023ac3bdd13a5b8dc43a0e339439f7bc0939c7cf0939c4fb4c391d642438f41f6038e580a538c86e5238b001f23865a8ca385f595938325980382cf5093815ca2938107309380d5f5637e84c3f37e1e1b637c59e1637bfadc837a406ab37802a0a37776f8d3703c9dd36f2c91736c91ef836b6d4133697fe283693f015366b96c1360fe657360bad60359353953580816d353e1d593523e6543514242134cda42634babbe9
  | 6, 6 => 0x48d43026489af42c487f37734850f94247cf607047c29fef47ab0413476d268747645d2c47573e5647392c36472139a046e7acd846d109d746794050464eb5bf461933284612183d46118fdb45ec339245db68e845c6d95345b923f04567a50b455c08b945112479450599314501e47444bb5b26449447d8446d93cb4437baf8442be887441bb06944159337440bebeb440ba43a43e231f743a5067a438b0f724357514443503d2942fe6fd042a3032a427c3d96422863f541edc90041b4620d4178be25416b059a413dfb8240caa1da409a8ea740820ea24062e37f403a7914402439774012e1be3fec53e83fa312553f7643833f75fe1d3f70d29b3f694f90
  | 6, 7 => 0x541c4af4540ef743535d116652fa860a52e74e2652c974d152ab316e52aa64e7528eb5035219286851ea379551e7037851e40011517261c35150ca9b513ef233512d5684511995e05113e17e5101172850843afa504a5caa500aed514ff50ea54ff2321d4fa115024f6285f64f2086314f1b22214e6a99434e4add614e3bda294e20cb724d4bb28e4d3d56b44d0f68634cdf4f584cbf415c4cbbae7f4c46d5224c423d1d4c1102054c0a0b1c4b9823d64b84228c4b80be414b5c35fd4b57cbcd4b43e6224b43288c4b1e5af24ad0e0c04a9305b54a81ff6b4a70dc2d4a12526f49fe6c9f49db861c49665861491efa7e491baf33490d4c924901772b48f4e7a1
  | 6, 8 => 0x60518cb360014f9b5fd8adcd5fbbae9e5fbac8665fadbe545fa40c235f9ccd985f5bfdc85f351ac25f1dfefd5ed89c585df80f0d5df30fd35dd44f7e5d9b456a5d95c3215d8811ea5d3a7f2c5d287d145d14b9175d0df6d35c73cb825c38b3885c2bc61f5bc2c3755b4703995ad492345ab35ded5a865afa5a68d83e5a5b70735a363ca55a02ea0e59c9910459c8663759b1a5a7599ff8645967260e593bb28b593971e158e7fd6558bedd37589828395897f3d65895d9d158611e7e58580a3657f4952e57edda74577db69d5775491856f9bfef564a22d2563889e455ef9c2155b87fd05507672254d7c5fb54d67b3e54cd9de354c5b426548cd09054532b66
  | 6, 9 => 0x6fab2c5d6f23651b6eeaa9146e82f2c26e4144cf6e11e6d46ddb50836d58f1a26cf7c60a6cec6c826ce8a7436ce1d4bc6c00903e6b73eb9c6b4088296b3baba96ad6a6e86ab807216a8cabe469c1c48a694b2f54691e832c689c4f2a67dd3aa0679b2633678b55e2676ea81a67687b94674c91316702abd866d65b6066d6247d66383030661921ec66186c0e65d84e0b65caf35465b923056585caa06581ad4e655e41d464f4dead649a04a164742ab463da268e63c9eea863ba77c463b5f74d638e07ac6345a8d16325de5362e8034862e54afb62d6c8b562c2f9eb6281036462417d9361fc841e61e7098a61be2cf161bc5307615bffc5610172f0607f595e
  | 6, 10 => 0x7e2aaab37e1cfe567df65fbc7d7851ed7d3b6ecf7d16e36f7ca268067c72a99c7c6716857c571ac67c4eb1947c34a6717c1072477bc5c70a7ba4b54b7b958d817b6e7d977b4e886a7b432a9b7b29e3547b1486677b0e073b7aee16b67a6d166f79f7cf4879b4a93c78bc62eb78b153cf7823b65877dff89f7759575177138830767cd55a75ed0b8d75d5e189756ce4b174dab24a74b2b2407498ce0b749350b67491944474282ffe73ca02fe7393095a7337f17d72ef29f372e1e7d672d00d7672d0057e72c47d8772c03d5172720555727175b17257b12a719e2fa9719ca2dc718e13ed71433f0a709f26c37067a3477066b88570614bb8705f80a2704236f7
  | 6, 11 => 0x9211294491d37f089145f0bc913ea28790ecee5a90af134f90887fab90439ded900e95238fa30acc8f4ba2318e9089318e716b6b8e0807d48e03f29e8df1a7be8cd0b2868be1f5b38bd2b21b8bbd73548bb47e6a8b81ce578b53a4238abd174d8a9bbd2189ac55868982cf1e8972e6b48912082a88fed04888d83dae88c05b6587374de38714e10a86d7808185d6707985719dbd8498bc26844d2d3c838e1d6b834da24c8349c2d28303e9ff82d93f1382a17232827a6dc282559811823dc6e981f91c5c818a75558169d3b281473914812bd5f881015fa680c86fbc80b259ce8080b267802f730580124b767facda547eb42ff87ea7cbb37e9364707e3d6bf6
  | 6, 12 => 0xa29f18e5a28bff1fa27f6b12a226d0efa160f490a11a65f1a0b2bb95a081f0849fed1f6c9fe748bd9dba0ae59d96f4fa9d1fc6439cc65d689cb9d8aa9c8a4ad79c6b875f9c5355d49c4c6fcc9c19db959bd77e3f9bb3e8b29b3740979b35d5dd9b1b7cb09aea92899a01c54799f535f899d89eea997b044898f7287c98eec57b98a22482988bb825984744ed983262cb981b2e0f97d7921197b43fda97acfa9097635985974b4fbd96f48f3296d61af296d418a0967551ca96474f5f963276a8962b12a595f4c2099509a74094f4875794c92f2494701cd2939fa35a939daeb5936ef9ae933277c0932a94ef92f351d892d229aa929859ae92522490922612dc
  | 6, 13 => 0xbc5bf401bc2a9c67bbd66d1abbd26af0bb8346b9ba977527ba8f9877ba5ff302ba43c3b6b9c31740b9bc343cb905b199b7ca9ec5b7c9b7f5b7133542b70248b5b6b1b15eb59faec6b4ae54e5b48f619fb47d40a3b4310875b39004cdb23882c8b220f209b1efa08fb19548b7b194571db124c054b0aa914dafd90ea9af2da09eae6ff92bae20cef2adfd4297adf348c9acfeb4c9acad345faaf1a1b1aa489a3aaa14605ea9f34e9fa9c78fb6a9bff0a6a9a649cfa9a2cde2a982159ba97e5d99a96afd36a8d650bca8c85a65a8a6d128a873cda6a77433d4a722201ea69f2fe7a6916affa5d8d565a59dad4ea4e7dde0a49acb3aa3853d2ca318cc09a2eb4b04
  | 6, 14 => 0xd5f9e096d5c42a5bd53d1dbfd4d3c4aed3c3db53d34b0226d33aafffd2fbb8dfd2183a25d0edb239d0ae5eebd074cd0ed0646d69cfe414cacfc8626dcf394339ce9eb055ce937c4dce121150cdb1f890ccc72856ccb5f352ccb12295cc0575c9cbf30e18cb99f6e5cb444273ca916abcca29c634c9a1556dc99ac18cc96f9096c955808bc953832fc8cdb91bc7ef212ec7798bb4c70ba1b6c6e54ad3c6cdc6abc67d57b8c5765d35c5159d4ec488faf2c446b84dc4360e58c30a346fc2eb1635c2dd0294c2978cbfc262c2f6c224e7ebc1fe19b9c09b32f4bf94efb9bf8afe1fbef5dd8abef5b6dcbeee9017be1cc437bdea0979bd48755ebd0bc883bca769bb
  | 6, 15 => 0xff76e33bfe75729dfe05e64efd5d543cfc194177fbfd8da8fbad1689fb978255fb454301fb24674df86f6741f7efebfaf73dbf44f5977cccf4989de0f46377bdf25dc3abf21d944ef1b5097cf0ab8376f00eb919efbd2108eda820a7eda6815debd0781dea433772e9cfa6e0e9b28e85e95f6c1ce8a151e7e857e834e7b0421ce682993be5c7e1f2e4ef8584e3f8dd58e2ec1f60e28d5352e1f5a7f4e1c66496e165e29be104ec55e068f562e049b47ee03f9dc3e0267829dfbe764adf1ad88bdee9e862de7dfbdcde2a07afdd666938dd19ba99d9d1e9f4d91cf544d91688eed8d4745cd84834fdd82f0282d7f12777d7b3355cd78e0730d71e4edad6a3d204
  | 6, 16 => 0xffa5d469
  | 7, 0 => 0x1917df971905e090183cf5ec1810845317be3d9c169343dd15dbc5361596f9cb14e910f014ca4f321479a1521410770713e5b59a13d4c3ef12f8c3e012b3656711db8166118d17b111502c2910f580801048d958100d2640100a5de30fcbce680faeeb520f74330a0eea56dc0e4920c70de422fe0d8cf9ff0ce010510c9b499d0b07501d0a2ca8ba09e42ab009be525c09119b5f08a6a9c7080638340790033e0742099c072d9590072bbdb906124c830591d377055cd66c047a2ae2043752820419a9cd03eddbd7033162f402f0c35e0270b44d024aaed401ec7d330174be5a015f4d660140517a00d3f8290057e27500445e29002471480019b970000ad39d
  | 7, 1 => 0x2fe8b9722f14051d2e04acf82dafe4b02d8639682d0430532c0f955c2be100c42b455bde2ad1a11b29e7781e29d1ad1e29b9f8862998de56296b2a2929490be728dd602f279c8b0c277dbe2f270a036c26ea0a7c26a23e2c2657f93625f25ad7254aa14124eaa76a24b0e14a24875ca8243673592404bbe823dced7d23dbdfb32379de5d235c090b22e83e7022c544e8218303922130870c21074e46207bf909207238df2047f69e2033a93c202a764b1f8b4e681f04e7601ed5b3871e9fffea1e8ce06a1e55eda31d95419e1d7537d51d179d621cd9c2571cbc6e9a1ca72cae1c62d89c1c5eac921c228e531ba7ba601b09456819e2ee1b19709d9f1935c2ad
  | 7, 2 => 0x46cc7f9e46ac07c8469f8f3d46757002464a3f0c4629113f4612183d455c08b9451ac6014506cf2444761ee243fba86743f3233943db926643c7a5f4433d73994335c3fa430409eb42d7f18e40c6f6b93f37faec3e9d6e233e06536c3dba9d333dabee3d3d91ae963d8564c03d5a29cd3d38f0303d13329d3ce57e703b7861213a7e3014395044ab39453b2b391d6424385e4bea37e1e1b6375633fa371e722c3715bba336cadebd3698091e36882b943613d20435ad99f93588a6fc357082ff34eee59e34a4666b3419f85e33d83d0b33191681331619ca32c08de532a6645e326c4fe8325b910d325007ce323bc50531ed859c31c4b291319c8f7131012bba
  | 7, 3 => 0x66ff5167669806a366267a5165ffdc4464bdeab864230d17640fe8196409d0e963321d226325e0b16325de536320ab1b6309964061e96ec160f64d095fc3080f5f6a7f735f059e3d5d4d25345c9aa8405c9924c05c53464c5afffa985aa99f0b59b1a5a75952ef9f586e295b58274cd157977ec5577b92a9576c39c3574c720b5717adb05690ec3b5690a3535652a31655e534d955a739675507672254692aec544cc37353b3f4fa5363d64c534f13c4528d62405170785d5142cddf5134f17a51314e36509ea664507167554f6502714f3502a64e13c9394d11cfd64d0f68634d04cf514ba01e7b4b36d1f84adeb0fb4ad0e0c04a4d2cfa49f0aeee46f005c3
  | 7, 4 => 0x88c5439888bfa5e3888448d4882a53318510a7bc850dca1d84874c808428f05a82c633ca81d71200809865ae801e18e87ff07cc67fa060127f8c66e57f6b08ef7eae91037dfb276e7df138f07dadf6ff7d67babb7d50b8437d4b9f487d0eb91f7ce6ec577bb37adc7bb1b9d87b36b1007ab726ff79f7cf4879e6595079e1a33079366641786d45bb78478fc577bc659c7758343f7733219976d14af175cbf9ce7549a52b739aca6a72449cf572356320719a2dca71845d4e7169364e708ed3a2705f80a2703f3c0f6e7cff466c5a70426c1f7c5d6bf1dd696ba1a1186b9161a06b164bdb6ad789756a40f8b6693a52bc6938afc167b44d076748fa00670febc6
  | 7, 5 => 0xadda1acbabb6540faab0e09baaa6bd3eaa887cb1a9b799e1a9b6b569a90a58b3a6962919a65ee6fca5a148c7a548429ca4a0bdbea3f8f0b6a3a36830a38a9f07a2eb4b04a20dc868a12d6506a05928a6a02817a69ec802419eae4deb9e53e4879e4c1e879cb6b9ff9c7421ac9aea92899a4076bd99363be198e3ed3a98e34b14987ebb9f98317d84971cba3496cdcf9195d41f0895b9eea395274f36943996fd93d2654a939fa35a92540d6b91f66c2b91528ace90e491de90c58a0a9039fc5b8e35b6ab8e3219eb8d9e5cbd8d8aed1f8c8743928bb5f80c8b9e8bfc8b09ba1c8a649c2789ac5586897fff01896f8b80896481788963477f8950541e88eff2ad
  | 7, 6 => 0xe11cdd0ae104ec55dd98a572dd73fd7add46f9a8dc905c7ddc777c0edb74171ed82f0282d82765ead5cb1079d48802bfd20aa370d1c459c0d170bc00d13b6571d05c61bccf85dfe4cf11e75acef2dfe0ccb12295cc3faac3cb16889fca61b66fca055bc1c9ee5049c7d0537ec612afe9c5f65da9c5eac0e2c482d21bc429007fc2b02888c2988ce0c0f74c09bf182b31bebf66eebe1f0121bd7d9bafbccfb5f2bc5c87d8bb311e90ba500fa9b9d93b43b9a0ab4db9197811b853971ab8137917b70248b5b65a762cb656ae86b59c86f3b52fe4b3b3059fb3b21c58e0b1c71136b170b179b1325975b0a7c5dab025ab54b01a020db017c727af98ac23aef3f911
  | 7, 7 => 0xff17278cfdab985afda2187efd52254bfb7103f8f89b7128f8746d9df701acb3f434caa2f2ede6a1f2c17530f2423e50f1e181bdf1189149efd07ccdefbc964cecc1d01cec76612be96fa448e8f5bf9ce8a151e7e8133f74e75332cae58bcf61e4ca4b6de45e7a81e1f5a7f4
  | 8, 0 => 0xf2c2b5abe396e8cbcff254fcc488faf29c350ceb7bfe5683778eff3e726ed448661921ec3d5d087d282bf17b1d179d620ea0e5d509119b5f040b6f33
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x28a80100d3504202
  | 4, 0 => 0x202204003204100040881510812020019020905104806908690190440201001902094420480aa02090080101102002022054c104804008688141441201000000054420480a884090180081103001902080043440a8840901001091010021a2054420480e1880100510812020019020800320410004088100081102a210240508400800008288080081103
  | 5, 0 => 0x10820400000008822010000000001208804020000000c000000120480200002122020040440d0a4210080081103001022040043440e8860900800000000021a2060000000c000000100000004002182000000000902401009044020100000008000000040000001d40412000000000751008804008088100000004000000074d1008040082880800000016098040350104802884090180000000a81024000000001000808818010d101000000094d1008068a40100b24c82000021a2060040440c000000000000003a210240281200804000000080109101002182014d200802a26010080081103002122020043440800000000010d103
  | 5, 1 => 0xa6102402003204100080881000000040010220544304802902090080000002000000020040440c0000002510c120160980402000000098260100000000000000000000100400000000200000000001022060040440c00000008000000100000006411008000000002000841032088040350204802a220100800c110100000002000000129a2010000000003629884000040440c0086881304c020100000008000000040000000800000010010220600000008000000153440201a88804020000000c000000100000001a6102401481048068a60100d2041201000000040000000e8a60100d3440201a298040344304806902090000000003
  | 5, 2 => 0x94c1048029020900800000040000000200000008004088080081102000822034420480c00408818000000400000000000000100000000d44842010020a20200000012a26290080041101002122020020440c00000010008410300000004000000000080881314c42010021a2020000000c00000018010d102a42184000000000c00840800000000100000004000000000000002000801000000000400000010000000000000003a408240200434406a264100800000000010220400210408000000180000002000000040000000c000000100081103869904030d310804004208100000002a68804000021040a926010080000002
  | 5, 3 => 0x20a202000000080000001c31002000021a20600000010004088180000004000000054d100806a040900431002000000000800000000004208100000003000000080000000a9a40100a1484201000000004110080400000020000000400000007513008058a621002148420020880402000000000000001314c420100000006000000100000000800000020021a20600000010000000180000003001082054c104800000000153041201001022040000000400860805304120020880402411008040000001800000030000000951300804004088180000003000000074d1008068a6010080000004a888040200404408000000100000001
  | 5, 4 => 0x4c932080400420810000000400000004000000029a20100a148420120880402000000000000000000c81040010220600000002a262100800000010021a204000000129a20100800000040021a2040000001000000018000000400202207481048010a4210080000004a298040200000012a220100d3041201001022040043440800000000010c10000000005493008069220100b04c020000000006411008068a40100800841020021a20344304804008088100000002001022040043440c004088180000000a68804020000000aa22010080101102a29004030531080692201008000000100102204004304018a6210080000003
  | 5, 5 => 0xa898040351008806a220100800000020000000000000010000000200000002a2102404c9320806a26010080000002a8990402000000100080881434c4201000000020000000a8840900b24c8201000000080030440688409005204120000108204000000040040881424c8201000000060000000800420818000000400102206000000080000000d30812010010220400000000000000153081200002122020020440c0000002324c820164990403513108040000002000411016098040200000010000000000000004a21824020000000800000005110c200001022040040440c000000054041200a60824020021040d0a4210080000004
  | 5, 6 => 0x1082040020440a9820900d304120100000001511008010a4210090440201a8980403051048040000002524402010021a2040040440c0080881d44c020100102205404308000000001524c02016499040000000010008688154440201a210240600320410000000180081103001022020043440800208808010410000102207501048000040881800000030020220400000002a22010080000004000000080040440c0000000544c020100202206002004000080881434c120100000008000000069840900800c810400000006000000100084080000000020000000549100806886090090440200a4880400000000100000001520c1201
  | 5, 7 => 0x8000000100040881000000030010220600000008002088080000001000000080000001000000008008110300202206c93208040000001d308120100000004000000000020880d4081200a49804014c204804000000100000003a89924020040440d926410080000001000000030521080482201000000000400000004c932080502401008000000200000008411008040000002000000010000000705104806a22010080084103000000080000000ea26210080000003208804020043440800000010010110200000006004244040040881d20c1201a210240041100804000000180000001000000014c204800004088180081101
  | 5, 8 => 0x100000000a88804034930080400000008000000400000009493008048220100000000010000000800210408002008010440200
  | 6, 0 => 0x68120080000608800008410100212203443048040000001000c010100000006000000080000001524402000000000600324404000000000000002000000000000000c00000010000000400000004000000100000001800000020000000000204404000000200000004a60824000010440102401000000000200000002000000080080080314c4200000000060000000c0000000800000000000000400000008000000252040200000000074c1048040000001800000020000000600000004000000100000003001922020000001000200808010910100000000000000000000001540412000000000481200800000000100000001
  | 6, 1 => 0x6098040000000010000000080000002a21824000000001000000018000e101a60824014c20080298209000000000300000002411008000000001000021010000000800000004000000180000004000000040000000400000010000e10100000004c13008069020900a1040200000000040000000c0000002324c8201000000054d100800000000180000003a89004020000000ea06090000000002000000060020040400620808010c100000000040000000c00000018000000300100200852108029060900000000030000c2014810480000000020008110300000006000000080040881001091010000000200000008000000100104100
  | 6, 2 => 0x400000008006088080109101000000020000000800000018000000000000006000384040080080510c1200000000060000000800000000000000200000004000000100000000d2041200000000074c2048040000001800c0101000000000000001000000000000000300000004003104050a421000000000000108207483048000040880d24c020042908401481048000000001324c82000000000744304800002088080000002000000060000000a82421000000000200188202812008040086080000841010000000400104404000000100000003000000040000840400000018010510100000009481048000060080d44c0201
  | 6, 3 => 0x600000008000000100000002a290040000000008002008000000002000802028120080000000010000000000000008000000080007080d0406200a488240000000008000000100041101000000054c2048000000000d40812000000000400000008000508000000003a8082400000000029020900104402000500c400000000080000000d30412000000000000038406a220100800801010000000550104800006208000000000000000040000000c0000000800c11010001c2034c2148000086080000000020000c20200000008002008000000002a2102402003204069020900000c410100000000000184040000000000c1101
  | 6, 4 => 0x80000000a902090000000002000042020000000c00000000000000400000006000000040000001000841020000000685210804000000254081200a210240151300806a06090000000003a60824014910080400030808010d10200000004000000050a421004310020000004200000000040060880b24c8200000000060000000400000015348020000000006004144040c01100510812000010020200000010000000180080101a608240216410802a040900320c520062988402000000040042880800c810142908400000000080000002000000030000000400000008000000000000003a610240000000004000000153041201
  | 6, 5 => 0x102204c53108029020900000c810100000006000000099264100524c020000080202001004040003080d10c120000000006411008040000000d3081200a48804000000000c000000000105101000000060000000000000012108020000000007511008000000001b14c42000018a2020000000c008088100000002000000034c0088029a20100d148020100000008000000068a05100058c0200a80824000000000800000010008410200000006000284040000000520c1201a8082400000000000003080d2041201000142000000000c0000000800c810100192202001044040000002411002000018220200000000000000100105101
  | 6, 6 => 0xa81924000000000c000000100000004a4880400000000100084080000c8101a808240148104802a020900000000020000000600000008002008000000003000000040000000c00010808000000100000000c13008000000001800811030000000200000000000000180104100a6880400000384000082880d24c02010021a202004344080000000d44402010018a2020000000c0000001800000036298840000008400008608000000003000000040020040288409000010810000102202000000040000001d4440201000000060010040400000010000000100000006000000080000000d10c1200a608240149100800000708080006100
  | 6, 7 => 0xa808240000000008002008000000002000000020020440c8220100000000024090040200204404000000180000001000000080e0288000000000000000020000000544204800004288080085101a89804020000000a886090000085100a488040149300800000000180000003a4082401511008029a2010010440200a8082400000184068a8010000000003000000060000000c00400808000000200080202000000080000001530812000000c202000000080000001000000010b18840000000004004088080002100000042020020440c0040881000811000021a2054d1008000000001800061012088040016104800000000180000001
  | 6, 8 => 0x212202c13008000000000d304120000000000000000100000001104402008420040000000012922010000109101409004000010040288409008000000200000008001044040000000801041000000000600000008000000200000000a48804000000000c000000100000004000042020000000e8003100001041000020a202004204000000001515002000000000600000000004008000000001000000080e008800000000180109101000000080000000c000000180012100000000094c21080000000010008410100000000003204000040881c30c820000000004000000080000001000000030000420200000001926410080000003
  | 6, 9 => 0xa4082402000000059060100304c02010000000741310800000000200000001000000040000000c000000180000002001822020021440400860800000a10000000008000000040000002000000030b21840000104400000000100000002a4980400000000100000000d108120100000006002104069a40100800000020010820200000004008488080100100000000000000000c000000180000000000000040043440400000008000000200000004000084040000001800c410162988401493008000000001000811010000000800000000822010000000002208804020000000e9840900800000030000000400434404000000100000004
  | 6, 10 => 0x420150304800000000180000002000000034d2008000020880800000010b0824000000000400840800000000200000000000000080064080800000030000000400104404000000000000002a4082400000184021064100000811010000000600000008004008080000002000000060000000c000000180000003000000040000000882201005244020100000008000000082c6010000000004000802020000000c000000080000001000000000000000c82201005304120040900402004044080000001800c4101a498040016100800004008020480200a808240000000008002088000081102a488040000104404000000180000001
  | 6, 11 => 0x40900401501048029220100c30c120000000004002104040000000800c81010000000600210400000000100000003a89804034800880000628808008110300000004c53108040000000800000020008220200414404000000100040101000822020000000800860800000000200082203502048019264100524c020100014202000184040086880d408120000082202002144000000001000000040008020241100800004208100000002000000020040440a984090000000001a88804020032040400000018000000200000006000000090240100058c8200a2804400003104040082880800000020000000600000012186210000000002
  | 6, 12 => 0x400000008008688100000002000000040000000400800800010c10000000008000000100000001b04c02000000000600000008002008080006100000000040000000c00030808000000200202205442048000042880904402010b080400000000080000000800000040000000750204800000000180000001a09904000000000c0020880a0480200000000000041040290609008010c10000000002c531080292201000000000000080202000000100064080d30812000000000600404408000308000000004000042020000000800000010000000200000008000484000082880800801000000000600000004000000104806200
  | 6, 13 => 0x32440682621000000000400080200001044040020880800000022088040148104800000000000000004000042024110080400000010000000300000004004244050a4210080000000000000000000000400000010000000420880400000000080000002324c820100180200000000100042880d2041200a29904000021040c0000001d3041201000000060000000a9060900504c82000000000400214404822010000000002000000034c210800006488080000000000042020000000d9264100d4081200000000020000000800000009044020000000004000000100000000d40412000000000600008404000000200000003
  | 6, 14 => 0x62988400000000018a62100d308120000102202002044080000000000000020020220600000008000308054041200a61024000001840000000010004110100000004000384028840900000000046410040150204800000000154041200000000034430480698409000000000264990400000000108220100104402000000000600104404000000180000001649904000000000ea0209000000e101208804000000000ea0209000000000100108200000000059264100000000020000000800100400002088080041101000000060010440400640800000e10000000002002044069840900d2041200649904000042440692601000480e200
  | 6, 15 => 0x80000000000000008000000000004201413208029260100104402010000000200018406a02090052440201a498040000000008000108000000001a400c40149300800240110000041101000000074400880000200808010510100000008c932080000000010000000100000002000000080000000324c82000000c203493008040001080800000010000000000000010000000080041101000000020000000aa2201008010410000190202000000048220100800000020000000000000010000000254041200001922000000000400000010000000400000004000000040003080000061010020a2020000000c000000080000003
  | 6, 16 => 0x0
  | 7, 0 => 0x2003004000000001800411010010a200001004040009080000000000001420000000004000000100000001001802000003840400000000001210000102200001004000001080000000020000000200038404004208000000002000042020042040000640808010c10000000002000284000062080800c51000000c2020020040000640800000000300000002003244000000001000c01010010a2000000840400420800000000300000006000084000086080000c91000010a20000000004008208000000002000000020000000c0000001000000000010220000000008000108000000002000802000010440000000008010c100
  | 7, 1 => 0x210200002004000000001000000000000c200000000080003080000c1100000000060000000c0000001000000030001c2000000000800000010000000300192200002104040000001800000030010a2000010440000090800000e1000001c200000000040000000800c5101000000060000000800000018000a10100082200004004000000001000c41000001c20000018404004088000002100001082000000000800800800000e100001822020000000400050800000000100000006003104000000001000c010000000000000000040000000800000020001c2000000840000200800000610000000002000000080000000000c4100
  | 7, 2 => 0x24200000184040000001800411000008220000038400000000180000001000042020000000c00800800000610100000004000000080042080000000010019020000000004000708080000001001082000000000c00000008000000200180200000184000000000800000020010a20200000008000000100000003000000040000000c00000010000000300108202000000080040880800411000000c2000000840400000010000000300000004001004040000001800c110000000002001044040000001001001000000000600008400000000180006100000802020000000c00408800000000300208200000084000000001800c1100
  | 7, 3 => 0x208200002104000000001000c0101000000060000000c008608000000003000000060032040400000010000a1010000c20000000004000000180000003000000060000000c0000000800c91000008220200000008000108000000001000000060000000400860800000a100000000000000000c00420800000610000000004000384000001080000000000000420200304400000000100000001002002000000000c0062080000000030000c200000084000000001800000020019220200000004000000000006100000000000030040000000018000000300000002003104000000001800401000000420000038400000708000084100
  | 7, 4 => 0x6004304000003080800c5101000802000030040000640800000a100002082000032040000000010001210000080200000184040003080800c9100001902000030440400800800000e100001902000000000c0040080800000030010820200104404000000080002100000000040000000c0007080000000030000c200000000040064080000000030000000400008400000000180000001000000040010040400070808000610000000006002144000060080001041000000000600324400000708080000003002082000032040400408800000000100004200000000040000001001081000000000400018400004208000000001
  | 7, 5 => 0xc2000021440000000008000a10000180202000084000020080000000020010a200000284040000001000021000019020000104400000000180002101000000060032040000820800000e100000042000000000000030800008010000210200000384000000001000000020010a20200000004000000080006100000000060000000000860800000000300000000003244040000000800c010000004202000000080000000800000010001c200001044000000000800c0101002082000001840000800800000e100002182000000000400010800000610000208200000000080020080000000020018220000300400000000180041100
  | 7, 6 => 0x20000000c00000010004010000000004000000000020880000401000000c2000041040000640800000610000080202000084000000000800c81000010a200001044000000001000c410100000004004004000020880000c810100192200000084000080080000000010008220000008400008208000006101002002000000840000010808000000100024200000184000000001800061000001c2000001840400090800008110100082202000000040084080000000000000000600000004000000100000003000242000003840400010800000000300000002002104000000000800851000000000200300400000000100002100
  | 7, 7 => 0x32440000010800000000100080200000184000064080000061000000c200004004000000000000c9101000042020001840000200800000000000082200002004000000000800c810000080200000000080001080800000010000c20200000004000108000000001
  | 8, 0 => 0x20000000000000000000000000000000000000040000000000000010000000000000000000000080000000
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
def facts : List SliceFact := [(Restriction4.dom, Restriction4.roots, Restriction4.goal, 8), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 7), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 424, 9, 64, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xf000f000f000f000f000f000f000f0, 4)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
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
private theorem tagChecked_420 : ∀ i, 420 ≤ i → i < 424 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 4 420 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 424 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36)) (range_split (range_split tagChecked_48 tagChecked_60) (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)))) (range_split (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)) (range_split (range_split tagChecked_156 tagChecked_168) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))))) (range_split (range_split (range_split (range_split tagChecked_216 tagChecked_228) (range_split tagChecked_240 tagChecked_252)) (range_split (range_split tagChecked_264 tagChecked_276) (range_split tagChecked_288 (range_split tagChecked_300 tagChecked_312)))) (range_split (range_split (range_split tagChecked_324 tagChecked_336) (range_split tagChecked_348 tagChecked_360)) (range_split (range_split tagChecked_372 tagChecked_384) (range_split tagChecked_396 (range_split tagChecked_408 tagChecked_420))))))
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
def goal : Nat := 0xeaaac888eaaa8888eaaac888eaa88888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 17, 81)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (311926108809197721685413384232643365000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [13, 0]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115228

theorem PEqualNP.Outside.L_meta_115228 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926108809197721685413384232643365000 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926108809197721685413384232643365000 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311926108809197721685413384232643365000 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311926108809197721685413384232643365000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115228.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [13, 0]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
