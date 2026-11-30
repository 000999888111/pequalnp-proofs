import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115045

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
def dom : Nat := 0xf000f0000000000000000000000000
def goal : Nat := 0xe00080000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (101, 103), (101, 117), (102, 103), (102, 118), (116, 117), (116, 118), (100, 103), (100, 117), (100, 118), (101, 119), (102, 119), (116, 119),
  (100, 119)]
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
def dom : Nat := 0xf000f00000000000f000f000000000
def goal : Nat := 0xe000800000000000a0008000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170260807362054288341569560903680, 54, 118)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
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
end Restriction2
namespace Restriction3
def dom : Nat := 0xf0f0f0f00000000000000000
def goal : Nat := 0xe0a0e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(74566544553830327495876935680, 69, 85)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xf0f0f0f000000000
def goal : Nat := 0xe0a0e08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xf0f0f0f0000000000000000000000000
def goal : Nat := 0xe0e0e080000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(319019586766684685897815441807591342080, 101, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xf0f000000000
def goal : Nat := 0xe08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def goal : Nat := 0xe0e0e08000000000e0a0e08000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (44, 45), (44, 46), (52, 53), (54, 55), (54, 62), (54, 118), (60, 61),
  (60, 62), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (108, 109), (108, 110), (116, 117), (116, 118), (124, 125),
  (124, 126), (36, 39), (36, 45), (36, 46), (36, 53), (36, 55), (36, 61), (36, 62), (36, 103), (36, 109), (36, 110), (36, 117),
  (36, 118), (36, 125), (36, 126), (37, 127), (38, 127), (44, 127), (52, 127), (54, 127), (60, 127), (101, 127), (102, 127), (108, 127),
  (116, 127), (124, 127), (36, 127)]
def dictW : Nat → Nat
  | 0 => 0xf080f08000000000f080f08000000000f000f00000000000f000f00000000000e0e0e0e000000000e0e0e0e000000000c0c0c0c000000000c0c0c0c000000000a0a0a0a000000000a0a0a0a000000000808080800000000080808080000000005050505000000000505050500000000030303030000000003030303000000000
  | 1 => 0xf0f0f0f0000000000000000000000000f0f0808000000000f0f0808000000000f0f0000000000000f0f0000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x41000001c00e0000000000003efbfffff8ffc7b6fffff8f8e7
  | 1 => 0x52400033030c0a48000660618034c00003f38f8490000070718
  | 2 => 0xf800007ff80018e0000f00fc031c0001e01f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfff56ed53d35fffe0488048424002a44ab0b280002a54a8c8a6
  | 1 => 0xfffcfdf36f6f7fff9b366969cbfffffffffffffffd5ab573759
  | 2 => 0x1ffffc07ff9003fffcf9f2dfc6ffff8f1e49f84
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa8754
  | 4, 0 => 0xa96435a87435a86525
  | 5, 0 => 0xa863050a86415a864306a864316a865436a864326
  | 6, 0 => 0xa86435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x1ba40639
  | 4, 0 => 0xb30e481813a55f3b0d2394ce
  | 5, 0 => 0xf04fd54fe4ef721cd07da6918c6dc7685be98f130524edd0
  | 6, 0 => 0xcc3ec187
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xcc3ec187be6942b6b8270531b61cd340875e6d770b8a136a01a8054f
  | 5, 0 => 0xfcca7eb4f215d230ecc0dc2ce2b367bbe0a84dafdeed2572cc3ec187cba16e66c8f48dcabbca6da0b305a8d9a0b23deba0525b5e9acd43c087396d00833acd957fbe3aaa6effb40f65dc81215bc40c0c59e8bf004d15743e44b212b72a04e86d1be40f581bbbe0a11962ffaf0b674d0e06cd1a4906ad9659
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xb25
  | 5, 0 => 0xcdc1d1807114c41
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
  ⟨dom, goal, roots, pairs, 11, 4, 128, widthAt, 2, 32, 0,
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
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0e0e080e0a0e0800000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xf000f000f000f000f000f000f000f0
def goal : Nat := 0xe0008000a0008000a0008000a00080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1246170260807362054355896594763612160, 86, 118)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xf0f0000000000000f0f0
def goal : Nat := 0xe080000000000000c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1137795174466405143674880, 13, 77)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f0
def goal : Nat := 0xe0800000e0800000e0800000c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4886793063879824343034704439541760, 13, 45)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal : Nat := 0xe0a0e08000000000e0a0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(74566544553830327499919196160, 5, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0a0e080e0a0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal : Nat := 0xe0e0e080e0a0e080e0a0e080e0a0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (5, 7), (5, 21), (6, 7), (6, 14), (12, 14), (13, 15), (13, 29), (13, 45), (13, 77), (20, 21), (22, 23), (22, 30),
  (28, 29), (28, 30), (37, 39), (37, 45), (37, 53), (38, 39), (38, 46), (44, 45), (44, 46), (52, 53), (54, 55), (54, 62),
  (54, 118), (60, 61), (60, 62), (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (76, 77), (76, 78), (84, 85), (86, 87),
  (86, 94), (86, 118), (92, 93), (92, 94), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (108, 109), (108, 110),
  (116, 117), (116, 118), (124, 125), (124, 126), (4, 7), (4, 14), (4, 15), (4, 21), (4, 23), (4, 29), (4, 30), (4, 39),
  (4, 45), (4, 46), (4, 53), (4, 55), (4, 61), (4, 62), (4, 71), (4, 77), (4, 78), (4, 85), (4, 87), (4, 93),
  (4, 94), (4, 103), (4, 109), (4, 110), (4, 117), (4, 118), (4, 125), (4, 126), (5, 127), (6, 127), (12, 127), (13, 127),
  (20, 127), (22, 127), (28, 127), (37, 127), (38, 127), (44, 127), (52, 127), (54, 127), (60, 127), (69, 127), (70, 127), (76, 127),
  (84, 127), (86, 127), (92, 127), (101, 127), (102, 127), (108, 127), (116, 127), (124, 127), (4, 127)]
def dictW : Nat → Nat
  | 0 => 0x500000005000000050000000500000003000000030000000300000003000000000f0f0f0f000000000f0f0f0f000000000505050505050505050505050000000003030303030303030303030300000000000f000f000f000f000f000f0000000000000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0f0
  | 1 => 0x30300000303000003030000030300000202000002020000020200000202000001010000010100000101000001010000000f0000000f000f000f000f000f0000000f0000000f00000f0f00000f0f0000000f0000000f0000000f0000000f0000000c0000000c0000000c0000000c0000000a0000000a0000000a0000000a0
  | 2 => 0x50f0000050f0000050f0000050f00000505050505050000050505050505000005050000050500000f0f00000f0f00000505000005050000050500000505000004040000040400000404000004040000030f0000030f0000030f0000030f00000303000003030303030303030303000003030000030300000f0f00000f0f0
  | 3 => 0xf0c00000f0c00000f0c00000f0c00000f0a00000f0a00000f0a00000f0a00000f0000000f0000000f0000000f0000000e0e00000e0e00000e0e00000e0e00000c0c00000c0c00000c0c00000c0c00000a0a00000a0a00000a0a00000a0a00000808000008080000080800000808000007070000070700000707000007070
  | 4 => 0x3000f0003000f0003000f0003000f0003000303030303000300030303030300030003000f000f00030003000f000f00030003000300030003000300030003000200020002000200020002000200020001000100010001000100010001000100000f0f00000f0f00000f0f00000f0f00000f0f0000000000000f0f000000000
  | 5 => 0x70007000700070007000700070007000505050005050500050505000505050005000f0005000f0005000f0005000f000500050505050500050005050505050005000500050005000f000f000f000f0005000500050005000500050005000500040004000400040004000400040004000303030003030300030303000303030
  | 6 => 0xf000f00000000000f000f00000000000f000c000f000c000f000c000f000c000f000a000f000a000f000a000f000a000f0000000f0000000f0000000f0000000e000e000e000e000e000e000e000e000c000c000c000c000c000c000c000c000a000a000a000a000a000a000a000a000800080008000800080008000800080
  | 7 => 0x1050105010501050105010501050105010301030103010301030103010301030101050501010505010105050101050501010303010103030101030301010303010101010505050501010101050505050101010103030303010101010303030301010101010101010101010101010101000f000f000f000f000f000f000f000f0
  | 8 => 0x3030303030303030000000000000000030303030000000003030303000000000303030003030300030303000303030003030202030302020303020203030202030300000303000003030000030300000302030203020302030203020302030203000300030003000300030003000300020202020202020202020202020202020
  | 9 => 0x505000005050000050500000505000005040504050405040504050405040504050005000500050005000500050005000404040404040404040404040404040403070307030703070307030703070307030307070303070703030707030307070303030f0303030f0303030f0303030f030303030303030303030303030303030
  | 10 => 0x5070507050705070507050705070507050507070505070705050707050507070505050f0505050f0505050f0505050f05050505050505050505050505050505050505050505050500000000000000000505050500000000050505050000000005050500050505000505050005050500050504040505040405050404050504040
  | 11 => 0x8080000080800000808000008080000080008000800080008000800080008000707070707070707070707070707070707070707070707070000000000000000070707070000000007070707000000000707000007070000070700000707000007000700070007000700070007000700060606060606060606060606060606060
  | 12 => 0xa050a050a050a050a050a050a050a050a020a020a020a020a020a020a020a020a000a000a000a000a000a000a000a0009090909090909090909090909090909080808080808080808080808080808080808080808080808000000000000000008080808000000000808080800000000080808000808080008080800080808000
  | 13 => 0xa0a02020a0a02020a0a02020a0a02020a0a00000a0a00000a0a00000a0a00000a080a080a080a080a080a080a080a080a080a080a080a080a000a000a000a000a080a080a080a0808080808080808080a080a08080808080a080a08080808080a080a000a080a000a080a000a080a000a0808080a0808080a0808080a0808080
  | 14 => 0xa0a0a000a0a00000a0a0a000a0a00000a0a0a000a000a000a0a0a000a000a000a0a08080a0a08080a0a08080a0a08080a0a08080a0a080808080808080808080a0a08080a0a00000a0a08080a0a00000a0a0808080808080a0a0808080808080a0a08000a0a08000a0a08000a0a08000a0a05050a0a05050a0a05050a0a05050
  | 15 => 0xa0a0a0a0a0a0a0a00000000000000000a0a0a0a0a0a00000a0a00000a0a00000a0a0a0a0a000a000a000a000a000a000a0a0a0a0808080808080808080808080a0a0a0a000000000a0a0a0a000000000a0a0a080a0a0a080a0a0a080a0a0a080a0a0a000a0a0a000a0a0a000a0a0a000a0a0a000a0a0a000a0a00000a0a00000
  | 16 => 0xb030b030b030b030b030b030b030b030a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0b0a0a0a0b0a0a0a0b0a0a0a0b0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 17 => 0xc080c000c080c000c080c000c080c000c0808080c0808080c0808080c0808080c040c040c040c040c040c040c040c040c030c030c030c030c030c030c030c030c000c000c000c000c000c000c000c000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b030303030b0b0b0b030303030b0b03030b0b03030b0b03030b0b03030
  | 18 => 0xc0c04040c0c04040c0c04040c0c04040c0c03030c0c03030c0c03030c0c03030c0c00000c0c00000c0c00000c0c00000c080c080c080c080c080c080c080c080c080c080c080c080c000c000c000c000c080c080c080c0808080808080808080c080c080c000c000c080c080c000c000c080c08080808080c080c08080808080
  | 19 => 0xc0c0c000c0c0c000c0c00000c0c00000c0c0c000c0c0c000c000c000c000c000c0c0c000c0c00000c0c0c000c0c00000c0c0c000c000c000c0c0c000c000c000c0c08080c0c08080c0c08080c0c08080c0c08080c0c08080c0c00000c0c00000c0c08080c0c080808080808080808080c0c08000c0c08000c0c08000c0c08000
  | 20 => 0xc0c0c0c0c0c00000c0c00000c0c00000c0c0c0c0c080c080c080c080c080c080c0c0c0c0c000c000c000c000c000c000c0c0c0c0808080808080808080808080c0c0c0c000000000c0c0c0c000000000c0c0c080c0c0c080c0c0c080c0c0c080c0c0c080c0c0c080c080c080c080c080c0c0c000c0c0c000c0c0c000c0c0c000
  | 21 => 0xc0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0d0d0c0c0d0d0c0c0d0d0c0c0d0d0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0d0c0c0c0d0c0c0c0d0c0c0c0d0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000
  | 22 => 0xe0a00000e0a00000e0a00000e0a00000e080e080e080e080e080e080e080e080e000e000e000e000e000e000e000e000e000c000e000c000e000c000e000c000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d05050505050505050d0d05050d0d05050d0d05050d0d05050d050d050d050d050d050d050d050d050
  | 23 => 0xe0c0a000e0c0a000e0c0a000e0c0a000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0c000c000c000c000e0a0e0a0c000c000e0a0e0a0c000c000e0a0e0a000000000e0a0e0a000000000e0a0e080e0a0e080e0a0e080e0a0e080e0a0e000e0a0e000e0a0e000e0a0e000e0a0c000e0a0c000e0a0c000e0a0c000
  | 24 => 0xe0e08080e0e08080e0e08080e0e08080e0e00000e0e00000e0e00000e0e00000e0e00000e0e00000a0a00000a0a00000e0e00000a0a00000e0e00000a0a00000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c00000000000000000e0c0e0c0a000a000e0c0e0c0a000a000e0c0e0c000000000e0c0e0c000000000
  | 25 => 0xe0e0c0c0e0e0c0c00000000000000000e0e0c0c0a0a00000e0e0c0c0a0a00000e0e0c080e0e0c080e0e0c080e0e0c080e0e0c000e0e0c000e0e0c000e0e0c000e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0c0c00000c0c00000e0e0a0a0e0e0a0a00000000000000000e0e0a0a000000000e0e0a0a000000000
  | 26 => 0xe0e0e0e000000000a0a0a0a000000000e0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c0e0e0c0c0e0e0c0c0e0e0e0c0e0e0c0c0e0e0e0c0e0e0c0c0e0e0e0a0e0e0e0a0e0e0e0a0e0e0e0a0e0e0e000e0e0e000e0e0e000e0e0e000e0e0e000e0e00000e0e0e000e0e00000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0
  | 27 => 0xe0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0e0e0e0e0e0e0e0e08080808080808080e0e0e0e0e0e0e0e00000000000000000e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0a0a0a0a000000000e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0e0e0e0e000000000e0e0e0e000000000
  | 28 => 0xf000f00000000000f000f00000000000f000e000f000e000f000e000f000e000f000c000f000c000f000c000f000c000f000a000f000a000f000a000f000a000f0008000f0008000f0008000f0008000f00000f0f00000f0f00000f0f00000f0f0000000f0000000f0000000f0000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 29 => 0xf000f0a0f000f0a0f000f0a0f000f0a0f000f080f000f080f000f080f000f080f000f050f000f050f000f050f000f050f000f030f000f030f000f030f000f030f000f010f000f010f000f010f000f010f000f000f000f000f000f000f000f000f000f000f000f000f000f00000000000f000f000f000f0000000000000000000
  | 30 => 0xf040f040f040f040f040f040f040f040f030f030f030f030f030f030f030f030f030f03030303030f030f03030303030f030f000f030f000f030f000f030f000f0303030f0303030f0303030f0303030f020f020f020f020f020f020f020f020f010f010f010f010f010f010f010f010f000f0c0f000f0c0f000f0c0f000f0c0
  | 31 => 0xf0808080f0808080f0808080f0808080f0800000f0800000f0800000f0800000f070f070f070f070f070f070f070f070f050f050f050f050f050f050f050f050f050f050f050f0505050505050505050f050f050f050f0500000000000000000f050f05000000000f050f05000000000f0505050f0505050f0505050f0505050
  | 32 => 0xf0a0a0a0f0a0a0a0f0000000f0000000f0a00000f0a00000f0a00000f0a00000f080f080f080f080f080f080f080f080f080f080f080f080f000f000f000f000f080f080f080f0808080808080808080f080f080f000f000f080f080f000f000f080f08000000000f080f08000000000f080f000f080f000f080f000f080f000
  | 33 => 0xf0a0f080f0a0f080f0a0f080f0a0f080f0a0f080f0a0f000f0a0f080f0a0f000f0a0f080f080f080f0a0f080f080f080f0a0f000f0a0f000f0a0f000f0a0f000f0a0f000a0a00000f0a0f000a0a00000f0a0f00000000000f0a0f00000000000f0a0c080f0a0c080f0a0c080f0a0c080f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0
  | 34 => 0xf0c00000f0c00000f0c00000f0c00000f0b0f0b0f0b0f0b0f0b0f0b0f0b0f0b0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f000f000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0a00000000000000000f0a0f0a0f000f000f0a0f0a0f000f000f0a0f0a0f000f000a0a0a0a000000000
  | 35 => 0xf0c0f080f0c0f080f0c0f080f0c0f080f0c0f000f0c0f000f0c0f000f0c0f000f0c0f000f0c0f000c0c00000c0c00000f0c0f000f0c0f0000000000000000000f0c0f00000000000f0c0f00000000000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0000000f0000000f0c0a080f0c0a080f0c0a080f0c0a080
  | 36 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f000f000f000f000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0f0c0f0c0f0c0f0c00000000000000000f0c0f0c0f000f000c0c0c0c000000000f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0f0c0f0c000000000f0c0f0c000000000f0c0f0c000000000f000f00000000000
  | 37 => 0xf0e0f0c0a0a00000f0e0f0c0a0a00000f0e0f0c000000000f0e0f0c000000000f0e0f0a0f0e0f0a0f0e0f0a0f0e0f0a0f0e0f000f0e0f000e0e00000e0e00000f0e0e0e0f0e0e0e0f0e0e0e0f0e0e0e0f0e0e0e0f0e0e0e0f0000000f0000000f0e00000f0e00000f0e00000f0e00000f0d0f0d0f0d0f0d0f0d0f0d0f0d0f0d0
  | 38 => 0xf0e0f0e0f0e0f0e0f0a0f0a0f0a0f0a0f0e0f0e0f0e0f0e0e0e0e0e0e0e0e0e0f0e0f0e0f0e0f0e00000000000000000f0e0f0e0f0c0f0c0f0e0f0e0f0c0f0c0f0e0f0e0f0c0f0c0a0a0a0a000000000f0e0f0e0e0e0e0e0f000f00000000000f0e0f0e000000000f0e0f0e000000000f0e0f0c0f0e0f0c0f0e0f0c0f0e0f0c0
  | 39 => 0xf0f00030f0f00030f0f00030f0f00030f0f00010f0f00010f0f00010f0f00010f0f00000f0f05050f0f05050f0f05050f0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000f0f00000a0a00000a0a00000a0a00000f0f0000000000000f0f0000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
  | 40 => 0xf0f0303000000000f0f0303000000000f0f02020f0f02020f0f02020f0f02020f0f01010f0f05050f0f01010f0f05050f0f01010f0f01010f0f01010f0f01010f0f000c0f0f000c0f0f000c0f0f000c0f0f000a0f0f000a0f0f000a0f0f000a0f0f00080f0f00080f0f00080f0f00080f0f00050f0f00050f0f00050f0f00050
  | 41 => 0xf0f07070f0f07070f0f07070f0f07070f0f05050f0f05050f0f05050f0f05050f0f05050f0f050505050505050505050f0f05000f0f05000f0f05000f0f05000f0f04040f0f04040f0f04040f0f04040f0f03030f0f03030f0f03030f0f03030f0f03030f0f030303030303030303030f0f03030f0f030300000000000000000
  | 42 => 0xf0f0a000f0f0a0000000000000000000f0f0a00000000000f0f0a00000000000f0f08080f0f08080f0f08080f0f08080f0f08080f0f08080f0f00000f0f00000f0f08080f0f080808080808080808080f0f08080f0f080800000000000000000f0f08080f0f00000f0f08080f0f00000f0f08000f0f08000f0f08000f0f08000
  | 43 => 0xf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0f0f0000000000000f0f0a0a0a0a0a0a00000000000000000f0f0a0a000000000f0f0a0a000000000f0f0a080f0f0a080f0f0a080f0f0a080f0f0a080f0f08080f0f0a080f0f08080f0f0a000f0f0a000f0f0a000f0f0a000f0f0a000f0f0a000a000a000a000a000
  | 44 => 0xf0f0c000f0f0c0000000000000000000f0f0c000c000c000f0f0c000c000c000f0f0b0b0f0f0b0b0f0f0b0b0f0f0b0b0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00000f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0f0f0a0a0f0f0a0a00000000000000000f0f0a0a0f0f00000f0f0a0a0f0f00000
  | 45 => 0xf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c00000000000000000f0f0c0c0f0f00000f0f0c0c0f0f00000f0f0c0c0c0c0c0c0f0f0000000000000f0f0c080f0f0c080f0f0c080f0f0c080f0f0c080f0f0c080f0f08080f0f08080f0f0c080f0f0c000f0f0c080f0f0c000f0f0c000f0f0c000f0f0c000f0f0c000
  | 46 => 0xf0f0e0c0f0f0e0c0f0f0e0c0f0f0e0c0f0f0e0a0f0f0e0a0f0f0e0a0f0f0e0a0f0f0e0a0f0f0e0a0c000c000c000c000f0f0e0a0f0f0e0a00000000000000000f0f0e0a000000000f0f0e0a000000000f0f0d0d0f0f0d0d0f0f0d0d0f0f0d0d0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f00000
  | 47 => 0xf0f0f000f000f0000000000000000000f0f0f00000000000f0f0f00000000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0e0e0f0f0e0e00000000000000000f0f0e0e0f0f0a0a0f0f0e0e0f0f0a0a0f0f0e0e0e0e0e0e0f0f0e0e0e0e0e0e0f0f0e0e000000000f0f0e0e000000000
  | 48 => 0xf0f0f000f0f0f000f0f0f000f0f00000f0f0f000f0f0f000f0f00000f0f00000f0f0f000f0f0f000f000f000f000f000f0f0f000f0f0f0000000000000000000f0f0f000f0f00000f0f0f000f0f00000f0f0f000f0f000000000000000000000f0f0f000f000f000f0f0f000f000f000f0f0f000f000f000f0f0000000000000
  | 49 => 0xf0f0f080f0f0f080f0f00000f0f00000f0f0f080f0f0f080a0a08080a0a08080f0f0f080f0f0f0800000000000000000f0f0f080f0f08080f0f0f080f0f08080f0f0f08080808080f0f0f08080808080f0f0f050f0f0f050f0f0f050f0f0f050f0f0f030f0f0f030f0f0f030f0f0f030f0f0f000f0f0f000f0f0f000f0f0f000
  | 50 => 0xf0f0f0a0f0f0f0a00000000000000000f0f0f0a0f0f0f000a0a0a0a000000000f0f0f0a0f0f0a0a0f0f0f0a0f0f0a0a0f0f0f0a0f0f0a0a0f000f00000000000f0f0f0a0f0a0f0a0f0f0f0a0f0a0f0a0f0f0f0a000000000f0f0f0a000000000f0f0f0a000000000f0f0a0a000000000f0f0f080f0f0f080f0f0f080f0f0f080
  | 51 => 0xf0f0f0c0f0f0f0c0f0c0f0c0f0c0f0c0f0f0f0c0f0f0f0c00000000000000000f0f0f0c0f0f0f000f0f0f0c0f0f0f000f0f0f0c0f0f0c0c0f0f0f0c0f0f0c0c0f0f0f0c000000000f0f0f0c000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f0f0a0f0f0f0a0f0f0a0a0f0f0a0a0
  | 52 => 0xf0f0f0f00000c0c0f0f0f0f00000c0c0f0f0f0f000005050f0f0f0f000005050f0f0f0f0000000f0f0f0f0f0000000f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0000000000000000000000000f0f0f0e0f0f0f0e0f0f0f0e0f0f0f0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0c0c0f0f0c0c0
  | 53 => 0xf0f0f0f080808080f0f0f0f080808080f0f0f0f0808080808080808080808080f0f0f0f080008000f0f0f0f080008000f0f0f0f0505050505050505050505050f0f0f0f0303030303030303030303030f0f0f0f010101010f0f0f0f010101010f0f0f0f000a000a0f0f0f0f000a000a0f0f0f0f000300030f0f0f0f000300030
  | 54 => 0xf0f0f0f0c0c00000c0c00000c0c00000f0f0f0f0c080c080f0f0f0f0c080c080f0f0f0f0c000c000c000c000c000c000f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0a0a08080f0f0f0f0a0a08080f0f0f0f0a0a00000f0f0f0f0a0a00000f0f0f0f0a0a00000a0a00000a0a00000f0f0f0f0a000a000a000a000a000a000
  | 55 => 0xf0f0f0f0f0f00000f0f00000f0f00000f0f0f0f0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f0f000f000f000f000f000f000f0f0f0f0f0000000f0000000f0000000f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0
  | 56 => 0xf0f0f0f0f0f0f0f00000c0c00000c0c0f0f0f0f0f0f0f0f00000505000005050f0f0f0f0f0f0f0f0000000f0000000f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 57 => 0xf0f0f0f0f0f0f0f0c080c080c080c080f0f0f0f0f0f0f0f0c000c000c000c000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a08080a0a08080f0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f01010101010101010f0f0f0f0f0f0f0f000a000a000a000a0f0f0f0f0f0f0f0f00030003000300030
  | 58 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0e0a00000e0a00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x82db6efffffff800639f1cf9f9c0db6cfffffffc000f3e79f383e01c71fffffffe00007f03f83ff001ffffffffff0000007ffffff
  | 1 => 0x8820817ffffff81c00600300064208207ffffffc01c00e007000e0fc0ffffffffe001fff0007fff07df76fffffff000ffc7fe3e1c
  | 2 => 0x8c31c7fffffff81f807c0fe0ffc61860fffffffc0fc03e01f003c208204000000007001800c00180820810000000007003801c003
  | 3 => 0x945146fffffff863819c0ce0f98208224000000001c00e007078e410409ffffffe1800600300021186db3fffffff03f00f9e7ce0f
  | 4 => 0x82081000000001c00600300064e38e3fffffffc3fc0fe07f07fe516dbbffffffe18e067c73e7e728a38ffffffff0c703381fc1ff
  | 5 => 0x9c71c3fffffff87f81fc0fe00fcdf0ddbffffffc3e3ff0078f87261871fffffffe1f007803f83ff30c306fffffff0f803c01e001c
  | 6 => 0x82081000000001c00600300060208224000000001c00e007078c0000000000000000000000000138e38ffffffff0ff03f81fc1ff
  | 7 => 0x186187000000007c01e00f00fe0a28a34000000031c0ce06707cc410418000000018006003003e018618b000000003f00f807c1ef
  | 8 => 0x410408000000003801c00e001d041043ffffffcc00100080080271c71fffffffe1fe07f03f83fe38038000000000ff00001fc000
  | 9 => 0xacb2c9fffffff99f827c13e107d369377ffffffcc1f1ce087cfce96c967ffffffe60e79f0439c1f492491fffffff307043821c203
  | 10 => 0xa9a6d9fffffff99c1e60f3e707d4d34cbffffffcce0f307983830249244000000007071838c181969a69dfffffff3c7073839c3f3
  | 11 => 0xadb6d9fffffff99f9e7cf3e707dcf3cdbffffffcfe0ff07f83872b6db67ffffffe67e79f3cf9c1f57cd76fffffff338ffc1e63e1c
  | 12 => 0xd34d1800000001f9c7ce3e607849248800000000e0e307183030104102000000000e007003800600000000000000000000000000
  | 13 => 0x2c06c0000000019f8000f3e00014d34c80000000ce0f307983830965962000000060e7873c39c06430c3000000003003c01e00e00
  | 14 => 0xf3eb3b7fffffffe07fe31c1f0e796d977ffffffff031cf8e0cfcfcb2ca9ffffffff818e0c7064215b6db3fffffff33f3cf9e7ce0f
  | 15 => 0xfbefbb7ffffffffc7fe3ff1f0e7b6db57ffffffff1f1cf8e7c84febaeadfffffffff18f8c7c6439edb6ddffffffffc7c73e39f3f3
  | 16 => 0x628a28000000078062031019002b2cb34000000331f0cf867c7cd4924980000001981860c3063e00820890000000007003801c1e3
  | 17 => 0x76d00000000007e3e39c0000003a05a000000003f1c0018e70001cb2cb80000001f818e0c7067e0cd34d90000000f07c43e21f3e3
  | 18 => 0xffffffffffffffffffffffffffff7df7fffffffffff1ff8ffcffffbefbfffffffffff8ffc7fe7ffedb6ddffffffffc7c73e39f3f3
  | 19 => 0x638e3800000007807e03f01f002db6d9800000033e3ef1f78f0714924880000001981860c306020124922000000003838c1c60c0c
  | 20 => 0x7be00000000007fc7fe00000003c07c000000003fe0001ff80001cf3ce80000001f81fe0ff07c20d75d720000000f38fcc7e63e0c
  | 21 => 0xfffffbffffffffffffffffff0ffffffffffffffffffffffffffffffffeffffffffffffffffffc3ff7df76fffffffff8ffc7fe3e1c
  | 22 => 0x7c0fc000000007ff8003ffe00031c71c00000003c03f01f80f8014924980000001981860c3063e01a69ab000000003f38f9c7cdef
  | 23 => 0x3fffffffffffffffffffffffffeffe0000000000ffffff8000000
  | 24 => 0x0
  | 25 => 0xa9a69d7ffffff99c1e60f307f60208224000000001c00e007078c000010000000000000000003c1e59654ffffffffc0c706383210
  | 26 => 0x10000000000000000003c000000000000000000000000000
  | 27 => 0x410448000000003801c00e0f1800000000000000000000000000000010000000000000000003c0000008000000000000000001e0
  | 28 => 0x130c306fffffff0f803c01e001c
  | 29 => 0x20000000000000000007800000000000000000000000000000000000000000000000000000
  | 30 => 0x400400000000003800000e000000002000000000000000000780000010000000000000000003c000000000000000000000000000
  | 31 => 0x410000000000003801c0000000200000000000001c0000000000100010000000000e00000003c008000000000000070000000000
  | 32 => 0x945146fffffff863819c0ce0f9c61862fffffffc0fc03e01f07be104113ffffffe00e00700383c60820890000000007003801c1e3
  | 33 => 0xf6db6effffffffe3e39f1cf9f9869a6ac00000000fce3e71f37be924933ffffffe60e08704387c618618b000000003f00f807c1ef
  | 34 => 0x7b6db77ffffffff1f1cf8e7cfcfdb6dbbffffffff8f8e7c73e7e7edb6ddffffffffc7c73e39f3f3
  | 35 => 0x249244000000007071838c1819492491fffffff307043821c203
  | 36 => 0x0
  | 37 => 0x92491000000001c1c60e306064aaaab7ffffffc31cece76737cc0410400000000000700380180000000000000000000000000000
  | 38 => 0x1041000000000001c00e0060000820800000000000e0070030000400000000000000700000000002082000000000003801c00c00
  | 39 => 0x1041000000000001c00e0060000800000000000000e0000000000410400000000000700380180000080000000000000001c00000
  | 40 => 0x80480000000001c0000e3000000820800000000000e0070030000400000000000000700000000002082000000000003801c00c00
  | 41 => 0x90410000000001c1c00e00600040000000000000e000000000002000000000000070000000000010000000000000380000000000
  | 42 => 0x8d34d1fffffff81f9c7ce3e607c49248bffffffc0e0e307183030249244000000007071838c1818124000000000003838c0000000
  | 43 => 0xd34d1800000001f9c7ce3e607d4d34cbffffffcce0f30798383034d356000000007e71f38f9bdf32cb26fffffff0f83bc1de0c1c
  | 44 => 0xfbefbb7ffffffffc7fe3ff1f0e7df7ddbffffffffe3ff1ff8f873efbeedfffffffff1ff8ffc7c39f7df76fffffffff8ffc7fe3e1c
  | 45 => 0x2000000000000000000780000010000000000000000003c000000000000000000000000000
  | 46 => 0x400400000000003800000e000000002000000000000000000780000010000000000000000003c000000000000000000000000000
  | 47 => 0x1041400000000001c00e006f00208224000000001c00e007078c104000000000000e00700000000800800000000007000001c000
  | 48 => 0x92495000000001c1c60e306f6049000000000000e0e300000000201210000000007000038c03c010090000000000380001c60000
  | 49 => 0x1041000000000001c00e0060000820800000000000e0070030000400000000000000700000000000080000000000000001c00000
  | 50 => 0x5145480000000039c1ce0e6f1828a080000000001ce0e7003000144000000000000e707000000008088000000000070001c1c000
  | 51 => 0x92000000000001c1c60000000040240000000000e000071800000410400000000000700380180002082000000000003801c00c00
  | 52 => 0x5145480000000039c1ce0e6f180820a00000000000e00700378004104000000000007003801800124922000000003838c1c60c0c
  | 53 => 0xc0040000000001f800000e00004924a800000000e0e3071837b0249244000000007071838c1818124922000000003838c1c60c0c
  | 54 => 0xd24d1000000001f9c60e3e606069020000000000fce300070000305312000000007e00738f83c6180980000000003f0001c7c000
  | 55 => 0xd3491000000001f9c7ce30606069822400000000fce3e007078c34c000000000007e71f00000001a6000000000003f38f8000000
  | 56 => 0x42082000000006006003001800671c70ffffffff0ff03f81fc03d0820800000001801800c0060001a69ab000000003f38f9c7cdef
  | 57 => 0x500900000000066000030c000021041200000003003001800c7810820800000001801800c0060008410480000000c00c0060031e0
  | 58 => 0xd249267ffffffe6061830c18f8292493000000033030c1860c7c14924000000001981860c300000a480000000000cc0c300000000
  | 59 => 0x5659668000000663e19f0cf8f9a92493000000033030c1860c7c369a69dfffffff9f1878c3c63f9acb2cdfffffffcc7c33e19f1f3
  | 60 => 0xf6db6effffffffe3e39f1cf9f9ab2cb34000000331f0cf867c7cfcb2cb9ffffffff818e0c7067e0b4d34e0000000cf8c3c61e31fc
  | 61 => 0x5b6db7000000067c7de3ef1efe7b6db77ffffffff1f1cf8e7cfcfdb6dbbffffffff8f8e7c73e7e6e5965c0000000fc0c7063833f0
  | 62 => 0xfbefbb7ffffffffc7fe3ff1f0e3df00000000003fe3ff00000001e03e000000001ff0000ffc0001f7df76fffffffff8ffc7fe3e1c
  | 63 => 0x4208200000000600600300180021041000000003003001800c003fffffffffffffffffffffffffff7df7efffffffff8ffc7fe3ffc
  | 64 => 0x52400000000006606180000000292493000000033030c1860c7c14024000000001980000c300000a4924c0000000cc0c3061831f0
  | 65 => 0x4618200000000603e01f00180021041000000003003001800c0014924980000001981860c3063e0a4924c0000000cc0c3061831f0
  | 66 => 0x500900000000066000030c00002804800000000330000186000010820800000001801800c0060008c30c90000000c07c03e01f1e3
  | 67 => 0x524926000000066061830c18f8292493000000033030c1860c7c14924980000001981860c3063e0a4924c0000000cc0c3061831f0
  | 68 => 0x5650448000000663e19c00e0f1ab28000000000331f0ce0000001592598000000198f860c33e3e0ac80800000000cc7c30001c000
  | 69 => 0x430c3000000006007c03e01e007b6db77ffffffff1f1cf8e7cfcd59659a000000198f867c33e3e6acb24c0000000cc7c33e1831f0
  | 70 => 0x500d0000000006600003ec0000259658800000030e3e31f18f0312ca0800000001871f18c0060008618680000000c00f807c03de0
  | 71 => 0x534d3600000006607d83ec1ef829a69b00000003303ec1f60f7c14d10400000001981f603801800a680000000000cc0fb00000000
  | 72 => 0x5a4480000000067c6180e300002c96c8800000033e0e31f78303160360000000019f0000fbc0000b012000000000cf80006180000
  | 73 => 0x5b6db7000000067c7de3ef1efe2db493000000033e3ef1860c7c16d924400000019f1f7838c1818b6c0000000000cf8fbc0000000
  | 74 => 0x4f3cf5800000061ffc7fe3fef7a79c10000000030ffe3f800c0010c30c00000001801f00f807801f7df7efffffffff8ffc7fe3ffc
  | 75 => 0x580d80000000067c0003ef00002c06c0000000033e0001f7800015d75da000000198ff67fb3fbe6a688200000000cc0fb01c00c00
  | 76 => 0x5f6040000000067ffde000e0002e9c80000000033fce3f860000170370000000019fe000fbf8000b6db6e0000000cf8fbc7de3dfc
  | 77 => 0x5f7966800000067ffdff0cf8f9afba6ac00000033ffefe71f37bd7dc00000000019fff7f0000000bedbee0000000cfffbc7dffdfc
  | 78 => 0x63800000000007807e0000000030000000000003c0000000000018038000000001e00000fc00000befbef0000000cfffbffdffdff
  | 79 => 0xe79e78ffffffff83fe1ff0ff01f1c71c3fffffffc03f01f80f8038fbeedfffffffe01ff8ffc7c38c71c700000000f00fc07e03e00
  | 80 => 0x6baeb9000000079c7e63f31f0633cf3c40000003c1ff0ff87f80d8e38e00000001e01f80fc07c01d75d72ffffffff38fcc7e63e0c
  | 81 => 0x740f4000000007e38003fce00033cf3e40000003c1ff0ff87ff8fcfbcedffffffff81ff8ff07c39e79e74ffffffffc0ff07f83e10
  | 82 => 0x6baeb9000000079c7e63f31f067befbf7ffffffff1ffcffe7ffcfdf6dbbffffffff8ffe7c73e7e6efa0000000000fc7ff38000000
  | 83 => 0xfffffffffffffffffffffffffffdf7ddbffffffffe3ff1ff8f873efbeedfffffffff1ff8ffc7c38e79e740000000fc0ff07f83e10
  | 84 => 0x63800000000007807e0000000031c00000000003c03f0000000018e38e00000001e01f80fc07c00c71c700000000f00fc07e03e00
  | 85 => 0x63800000000007807e0000000030070000000003c00001f8000018e38e00000001e01f80fc07c00c71c700000000f00fc07e03e00
  | 86 => 0x638e3c00000007807e03f01ff031c71c00000003c03f01f80f8018e38f00000001e01f80fc07fc0c700080000000f00fc000001e0
  | 87 => 0x641e448000000783801ff0e0f1b20f0000000003c1c00ff8000019040000000001e0e0070000000c81c800000000f070007e1c000
  | 88 => 0x679e380000000783fe1ff01f0033c82240000003c1ff0e007078d9e40000000001e0ff870000000cf1cf00000000f07fc07e1fe00
  | 89 => 0x63800000000007807e0000000030070000000003c00001f800003df7dfbffffffff8ffe7ff3ffe6cf3cf90000000f07fc3fe1ffe3
  | 90 => 0x638e3800000007807e03f01f0031c71c00000003c03f01f80f8018e38e00000001e01f80fc07c00c71c700000000f00fc07e03e00
  | 91 => 0x6ba491000000079c7e60e3060635d00000000003ce3f300000001ae3ae00000001e71f80fcc7c00d25c000000000f3838c7e00000
  | 92 => 0x640e4000000007838003f0e0007df7ddbffffffffe3ff1ff8f871aebae40000001e71f98fcc7c18d75c700000000f38fcc7e03e00
  | 93 => 0x6baebd000000079c7e63f31ff633cf3e40000003c1ff0ff87ff8d9e40000000001e0ff870000000cf20000000000f07fc38000000
  | 94 => 0x6fb000000000079ffe7c00000037cf7e40000003cfff0ff9fff8db4fb560000001e7e71ffcf9bded81d800000000f3f0007e7c000
  | 95 => 0x72400000000007e0618000000038078000000003f00001fe00001befbf60000001e7ff9ffcfffdedf7d720000000f3ffcffe63e0c
  | 96 => 0x738f3800000007e07e03fc1f0039c00000000003f03f000000001c93c980000001f81860ff063e0e49c000000000fc0c307e00000
  | 97 => 0x73cf3800000007e07f83fc1f0039e71c00000003f03fc1f80f801cf24980000001f81fe0c3063e0e780000000000fc0ff00000000
  | 98 => 0x700f0000000007e00003fc00007df7dfbffffffffe3ff1ff8fff3df7dfbffffffff8ffe7ff3ffe6e79e7c0000000fc0ff07f83ff0
  | 99 => 0x73ce3800000007e07f83f01f0039e00000000003f03fc00000001cf00000000001f81fe00000000e71e700000000fc0fc07f83e00
  | 100 => 0x765f6680000007e3e19ffcf8f9ba07a000000003f1c001fe70001d039000000001f8e000fc38000e79e7c0000000fc0ff07f83ff0
  | 101 => 0x77d00000000007e3ff9c0000003be02000000003f1ffc00070001de7df20000001f8ff87ff3ffc6ef32000000000fc7fc3e180000
  | 102 => 0x780f8000000007fc0003ff00003befbf40000003f1ffcffe7ffcddf7cf80000001f8ffe7ff07fe0efbcf90000000fc7ff3fe1ffe3
  | 103 => 0x7bedb700000007fc7fe3ef1efe3df00000000003fe3ff00000001ef3ef80000001ff1fe0ffc7fe0f75f720000000ff8fcc7fe3e0c
  | 104 => 0x7c000000000007ff80000000003fffffc0000003ffffffffffffdefbefc0000001ff1ff8ffc7ff8f7dd720000000ff8ffc7e63e0c
  | 105 => 0x7c2fc100000007ff8063ffe0067e37e1bfffffffffc0f1fff0073f0ff07fffffffffe01ffff801ef81f800000000fff0007ffc000
  | 106 => 0xfedb6effffffffffe39f1cf9f9ff67f53ffffffffff1c1fffc841f07f020000001ffe007fff8007f93f91ffffffffff043fffc203
  | 107 => 0x7c0fc000000007ff8003ffe0003e000000000003ffc0000000001f03f000000001ffe000fff8001ffdf76ffffffffffffc7fe3e1c
  | 108 => 0x7c0fc000000007ff8003ffe0003e07e000000003ffc001fff0001f000000000001ffe0000000000f800080000000fff00000001e0
  | 109 => 0x7d041000000007ff9c00e006003e07e000000003ffc001fff0001f000000000001ffe0000000000f820890000000fff003801c1e3
  | 110 => 0x7e082000000007ffe0030018003e9a6ac0000003ffce3e71f37bdf4bf440000001ffe718fff9818fa49220000000fff38c1c60c0c
  | 111 => 0x7f8e3800000007fffe03f01f003fb6db80000003fffef1f78f7f1f9659a0000001fff867c33e3e6fc924c0000000fffc3061831f0
  | 112 => 0x7fcf3e00000007ffff83fc1ff83fd75c80000003ffff31f98f831fe79f20000001ffff87fc3ffc6ff1ff00000000ffffc07fffe00
  | 113 => 0x7ff08100000007fffffc0300067ff8c1bffffffffffffe0780073ffc307fffffffffffff00f801effe0000000000ffffff8000000
  | 114 => 0x7ff00000000007fffffc0000007ffd953fffffffffffff8e0c841ffc1020000001ffffff0038007ffe491fffffffffffff821c203
  | 115 => 0x7ff00000000007fffffc0000003ff80000000003fffffe0000001ffc1120000001ffffff00383c6ffe0000000000ffffff8000000
  | 116 => 0x7ffe3800000007fffffff01f003ffc9300000003ffffff860c7c1ffc0000000001ffffff0000000ffe9220000000ffffff9c60c0c
  | 117 => 0xffff800000000fffffffffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x54a94000229914c9e10000000019326400031a18d181c000000003870e00007b03d837a0000000003fff0000006fffeff
  | 1 => 0x3f80fe001bff0007efe00000001122420009284942818
  | 2 => 0x1021c380480240f605e8000000081020402401200900140000000408102012009004800a00000002040810090048024005
  | 3 => 0x20408002100880440c0000000010204001080440220600000000000000000000000000000000000204c990090048634607
  | 4 => 0x40810104801400a000c0000000183060412c05602b06140000000812a500840224532784000000040838704201101ec1bd
  | 5 => 0x50a14184c81640b200e800000024409082424a0050a060000000102070e12005003d817a00000008102020900280140018
  | 6 => 0x50a14384c81640b201e8000000183061412c05602b0694000000040810a012009004804a0000000c183020d203901c8198
  | 7 => 0x70e1c386d81ec0f60de80000003870e1c36c0f607b06f4000000183060c1a407203903700000000e1c3870db03d81ec1bd
  | 8 => 0x81020408202101081010000000000000000000000000000000001c3870e1b607b03d837a0000000e003800db00001ec080
  | 9 => 0x912244886823411a103800000042a10a041114c0844d0800000020c883220818d0420c0e00000010204081040420210202
  | 10 => 0x100064c9101000b1a3038000000800000088080040000000000004000000440400200000000000014285081460530298382
  | 11 => 0x181020419212109081010000000a040808ac08a045000600000004408102452409204800a0000002110042220b281002818
  | 12 => 0x193264c9969634b1a303800000089122448a4a12509101400000024c993221a18d0c68c0e00000002448910090848424405
  | 13 => 0x19006401969000b1a0000000000c993264cb4b1a58d181c00000064c993265a58d2c68c0e0000003060c183242c21610602
  | 14 => 0x88021000494000140c000000002a00a000114c0004d08000000000000000000000000000000003264c9932d2c69634607
  | 15 => 0x100000011010008000000000000408102041010808408080000001020404120050028003000000004081000420110088180
  | 16 => 0x2850a142822211108921000000152a54a151914c8a64f080000008912240884822411238000000054a952854645322993c2
  | 17 => 0x2a540002a32298000080000000150054015180008a60200000000a952a50a8c8a6453278400000054a952854645322993c2
  | 18 => 0x3a54a943b3329994c9e1000000172e5ca97591ec8f64f68000000ad5ab52a9e8af457a78e00000054a952854645322993c2
  | 19 => 0x50810205105802c014000000002a44890aac2ca1650a06000000112244851212509285030000000a912242ab0b285942818
  | 20 => 0x548800055859408000000000002a008802ac080165000000000015224485561650b285030000000a912242ab0b285942818
  | 21 => 0x5c993255da5b52da950d0000002b468d0abcace5672a660000001562c587573659b2cd03a000000a912242ab0b285942818
  | 22 => 0x7e01b807fb1003dec0400000003c68d1a3c93d09e84e9080000019b366c59a5a72d3973b0000000fdbb76aff6f7b7bdbbda
  | 23 => 0xffffff802040800004002002007fffffc00000100000000000080000001fb76ed5fedef6f7b77b4000000fdb8000ff6f7b1000100
  | 24 => 0xffffff812244a8048424212212ffffffc09100000242120000003fffffe04011000120000848001ffffff00408140000800400420
  | 25 => 0xffffffb24489233130898448f07fffffd52a54b151914c8a64f8bfffffe891224888482241123c1ffffff02448950090848424425
  | 26 => 0xffffffa36644aa25a4ac212292ffffffd191665512c21292b1297fffffe89932688849224912bc1ffffff42c58b5409484a425465
  | 27 => 0xffffffaa74e9c2a3269934cbe17fffffd43870e1411308984590bfffffe8d9b36a89692b495abcbffffff46cd12444b495a0891e0
  | 28 => 0xffffffa970e5c286a61131ab217fffffd491725543421298d1097fffffea1c3878a089844c22cc5ffffff58f1e3a5944ea275165a
  | 29 => 0xffffffaa70e9c2a3261134cb617fffffd52274915190449a64783fffffea5cb97aa1a98d4c6accfffffff52e489550d4c68424425
  | 30 => 0xffffffab00ec02a7800135e0407fffffd5bb76f553d35e9af5f9ffffffea9d3a78a8c9a64d32fc5ffffff54e9c385464d32611742
  | 31 => 0xffffffab760002a7a6bc0000807fffffd5b870e153d308984590bfffffead12248a9e82241123c1ffffff564489554f0848424425
  | 32 => 0xffffffab76edeaa7a6bd35ebf3ffffffd5bb76f553d35e9af5f9ffffffeaddbb7aa9e9af4d7afcfffffff56eddbd54f4d7a6bd7e7
  | 33 => 0xffffffaa54a962a3229914c9f17fffffddbb76f5dbdb5edaf5f9ffffffeaddbb7aa9e9af4d7afcfffffff5efdfbf5df4ffa7fd7ff
  | 34 => 0xffffffc48912344849424a141c7fffffd5bb76f553d35e9af5f9ffffffead53b50a9e8a64d7a785ffffff54e9d385464d326997c2
  | 35 => 0xffffffc4a952b4484d426a161c7fffffe0d1a356026613309b097ffffff522448d561650b285071ffffff993264e99496a4b52a3a
  | 36 => 0xffffffc5ab12344ccd664a141c7fffffe2d522562666b21091097ffffff162558d1332509acd071ffffff8a46a95899084cd64425
  | 37 => 0xffffffd4a95295585d42ea160c7fffffe952a54298ae45722b603ffffff42850a1441700b805801ffffff8b56ad78999accd66c3d
  | 38 => 0xffffffd1a346ad14dc26e13612ffffffe8d1a1428a6e13700b003ffffff468912b453709284884bffffffa142854a20b805c02c20
  | 39 => 0xffffffd4a94285585d42e016007fffffea54891aac2ea1650a0e3ffffff52854a1561700ba85801ffffffa912a46ab0b285d42838
  | 40 => 0xffffffd50154055c9002eb20007fffffead5ab5eae6eb3759b0f7ffffff56ad5af573759bacd87bffffffa952a56ab0ba85d42c38
  | 41 => 0xffffffd5a142855cdc02e016007fffffead5ab5eae6eb3759b0f7ffffff562448d573650b285071ffffffaa44895ab92849424425
  | 42 => 0xffffffd5ab56bd5cdd66eb361effffffead5ab5eae6eb3759b0f7ffffff56ad5af573759bacd87bffffffab54000ab9bac9000000
  | 43 => 0xffffffddbb76fddedf76fbb71fffffffead5ab5eae6eb3759b0f7ffffff5ebd7af5f777bbbddb7bffffffab56ad7ab9bacdd66c3d
  | 44 => 0xffffffd5ab56bd5cdd66eb361effffffead5890aae6eb3650a063ffffff52a54a5561750ba85831ffffffa912246ab0b285942838
  | 45 => 0xffffffe8f1e3c6826e13709f217ffffff3f7efdf36f6f7b7bf7f7ffffff9b366cd9a5a72d3973f1ffffffc993266c90d286943878
  | 46 => 0xffffffef01fc06ef80037fe0407ffffff7ffffff77f7ffbffffffffffffbbf7efdbadbf6dfb7ff5ffffffd9f3e7ed94dea6f53e7a
  | 47 => 0xfffffff2e5cba7317c8be45ef07ffffff7ffffff77f7ffbffffffffffffbffc48dbbfbff9285271ffffffdf13fc6ddf9286ffe8b8
  | 48 => 0xfffffff7efdfbf7dfdefef7efefffffffbf70003befef64000403ffffffdd17749df6c22fbda3c1ffffffee03b80efb2007dec080
  | 49 => 0xfffffff9f3e7ef96fe37f1bf33fffffffc78f1e3c93f09f84f90bffffffe3c3871e49f846c22c85fffffff0e3c38f246c27e11642
  | 50 => 0xfffffffbf7efefb7febff5fff3fffffffdfba143dbff5f700b403ffffffefd8001edffaf2000201fffffff603d80f6f2007ebc080
  | 51 => 0xfffffffdfa0007deff748000007ffffffeb8fae3ef5b09fdd590bfffffff7efdfff7bfddfeefcfffffffff9f3e7efb4fea7f53e7a
  | 52 => 0xffffffffffffffffffffffffffffffffff7efdfbfdbfedff6ffebfffffffbc7ef1fedf84ffb7d85fffffffbf7efffbdfeeff77e7f
  | 53 => 0xffffffff00ec07ff9001b5e0407ffffffffffffffffffffffffffffffffffffdfffffffffeefefffffffffff7fffffffeeffffeff
  | 54 => 0xffffffffabfebfffdd67fff65effffffffd57603ffeeb2daf0203fffffffddff7bffedaffffafcffffffffe03f80fff2007ffc080
  | 55 => 0xffffffffff56bffffffeeb369effffffffff76f7fffffedaf5f9ffffffffff912bffffff2848a4bfffffffffc000ffffff9000100
  | 56 => 0xffffffe0c18326006803401c307ffffff0e1c387027413a09e117ffffff83060c1801a00d007081ffffffffffffffffffffffffff
  | 57 => 0xffffffe60198066900034e40407ffffff366cd9b34b4e5a72e7e3ffffff93264cd921a50d2870f1ffffffc58b164c42d11688b9e0
  | 58 => 0xffffffe6cd9b366969cb4e5cfc7ffffff366cd9b34b4e5a72e7e3ffffff9b366019a5a72d390301ffffffcd98000cd2d390000100
  | 59 => 0xffffffe7cf9f3e6de9ef4f7cfefffffff3e7cf9f36f4f7a7be7f7ffffff9b366cd9a5a72d3973f1ffffffcd9b366cd2d3969cb9f8
  | 60 => 0xffffffead5ab46a36a9b54dde17ffffff76eddbb75b5edaf6efebffffff9b366cd9a5a72d3973f1ffffffcf9f3e7cdbd3de9ef9fd
  | 61 => 0xfffffff6cd9b377979cbce5cfc7ffffff76eddbb75b5edaf6efebffffffb956e51bac8a6d7b2785ffffffddbb76edd6d7b6bdbbfa
  | 62 => 0xfffffff6cd12177979caca148c7ffffffb660003bcbce44000403ffffffd806601de4400f390101ffffffe993262eb0f287943858
  | 63 => 0xffffffe1e3c7ae04ec27613e32fffffff070e1c3003601b00f103fffffffb76eddfedef6f7b77f5ffffffed9b366ef2f3979cb9f8
  | 64 => 0xffffffe7ee44ae6dedec212292fffffff3e6ef9b36f4e5b7be7e3ffffff9c077019b6000dbd8101ffffffcddbb76cd2db96dcbdf8
  | 65 => 0xffffffebf78306a7eebf401ca07ffffff478f1e3413709b84f90bffffff9fbf7ef9b7b7bdbdfbfbffffffcfdf366cdbdbde9cb9f8
  | 66 => 0xffffffee71f9c6eb26137ecb617ffffff700fc03758001bf60203ffffffb7efdffb3bbdddeefcffffffffd7efdfdd4fdd7eebffe7
  | 67 => 0xffffffeffffffeefefff7ffffffffffff7fefffb77f7edbffffebffffffbfbffefbbfb7bdfffbfbffffffddfbf7edd6dfb6fdbffa
  | 68 => 0xffffffeffeedeeefeffd35ebf3fffffff7ff000377f7fe0000403ffffffbf37fcdbbfa72dfff3f1ffffffdf99d80ddfd3926bc180
  | 69 => 0xfffffff0e1c387107c03e01e207ffffff7ffffff77f7ffbffffffffffffbffffffbbfbffdffffffffffffdfff366ddfdffe9cb9f8
  | 70 => 0xfffffff601d807791003ee40407ffffffaf5ebdfae7eb3f59f1f7ffffffd7ae0c1d73f59f007081ffffffe7cf9f5e6bf95fcafde5
  | 71 => 0xfffffff7efdfbf7dfdefef7efefffffffb76eddbbcbee5f72f7e3ffffffdbb50a1de5f72b805a01ffffffedd8000ef2fb91000100
  | 72 => 0xfffffff7cd54077df9caeb20807ffffffbd5ef5fbeeeb3f7bb2f7ffffffdc07701df6400fbd8101ffffffee03300efb20079c8080
  | 73 => 0xfffffff7efdfbf7dfdefef7efefffffffbf7cd9bbefef7e72e7e3ffffffdfbd5afdf7f7bbacda7bffffffefdc000efbfbd9000100
  | 74 => 0xffffffffffffffffffffffffffffffffffffc183ffffffe00e503ffffffe3c78f1e49f84fc27c85ffffffefdfbf7efbfbdfdefdfd
  | 75 => 0xffffffff71fdc7ffb613ffeb617fffffff80fe03ffc801fff0203fffffffffffffffffffffffffffffffffdfbc78ff6ffb7e13f42
  | 76 => 0xffffffffeeec07fffdedb5e0c07fffffffffcc03ffffffe720603fffffffc07f01ffe400fff8101ffffffffffffffffffffffffff
  | 77 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8001ffffff2000201ffffffffdfff7ffffbdffffdfd
  | 78 => 0xfffffff8f00007927e108000007ffffffc3870e3c91b08d84590bffffffe007801e48400fc20001ffffffffffffffffffffffffff
  | 79 => 0xfffffff8f1e3c7927e13f09f217ffffffc78f1e3c93f09f84f90bffffffe3e7cf5e49fd4fea7cb5fffffff1e3c78f24fc27e13e42
  | 80 => 0xfffffff9f3e7cf96fe37f1bf23fffffffcf9f3e7cb7f1bf8df91fffffffe7cf9f3e5bf8dfc6fc8ffffffff1e3c78f24fc27e13e42
  | 81 => 0xfffffffa01e807b31003f4c0407ffffffd7af5e3d9bf4dfa6ff0bffffffe3e78f5e49fd4fc27cb5fffffff1e3c78f24fc27e13e42
  | 82 => 0xfffffffcf9f3d7da7f53fa9f2d7ffffffd7af5e3d9bf4dfa6ff0bffffffebd2a51ecdfa66532785fffffff5e8000f66fd31000100
  | 83 => 0xfffffffefdfbd7fb7fdbfedfed7ffffffe7cf9ebed3fa9fd4f96bfffffff3e4485f69fd4b285031fffffff9f3e7afb4fea7f53e5a
  | 84 => 0xfffffff9f244af96fe34a12212fffffffcf90003cb7f1a4000003ffffffe7c79f1e5bf84fc6fc85fffffff1e3c7cf24fc27e13e62
  | 85 => 0xfffffffaf40007b37e988000807ffffffd00f403d98801fa60203ffffffe7cf9fbe5bf8dfc6fccffffffff3e7c78f2dfc6fe13e42
  | 86 => 0xfffffffbf7efefb7febff5fff3fffffffdf9f7f7dbff1bfaffb9fffffffebd7af9ecdfa6fd37fc5fffffff5e9124f66fd330891e0
  | 87 => 0xfffffffb77edefb7b6bff5ebf3fffffffdbbf003dbdb5ff840403ffffffedd8001ededaf2000201fffffff603d80f6f2007ebc080
  | 88 => 0xfffffffbf7e3c7b7febff09fa17ffffffdfb76f7dbff5edaf5f9fffffffefd8001edffaf2000201fffffff7e3df8f6ffc27ebfec2
  | 89 => 0xfffffffcf80007da7f508000007ffffffe44f91bed2ca1fd4a0e3ffffffefdfbfbedffaffd7ffcffffffff7efdfdf6ffd7febffe7
  | 90 => 0xfffffffdfbf7ffdeff77fbbf3ffffffffefdf3f7ef7fbbf8df99ffffffff7e7dfdf7bfd4feefcf5fffffff9f3e7efb4fea7f53e7a
  | 91 => 0xfffffffdfb56bfdeff76eb361efffffffefd0003ef7fba4000003fffffff7c7df1f7bf84feefc85fffffffb57c00fbdbacfe10000
  | 92 => 0xffffffff01fc07ff9003ffe0407ffffffefdfbffef7fbbfddf9fffffffff7efdfff7bfddfeefcfffffffffbf7c78fbdfeefe13e42
  | 93 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc48dffffffb285271fffffffffc000ffffff9000100
  | 94 => 0xfffffffffe0007fffffc8000807ffffffffbfff7ffff5ffffff9ffffffffffffffffffffffffffffffffffe03f80fff2007ffc080
  | 95 => 0xfffffffecc0007fb79c88000807fffffff00fc03fd8801ff60203ffffffffffffffffffffffffffffffffffffeffffffffff77f7f
  | 96 => 0xfffffffef1fbc7fb7e13fedf617fffffff780003fdbf084000003fffffffb37ecdfede72ffb73f1fffffffd9bc00ff6f397e10100
  | 97 => 0xfffffffefdfbc7fb7fdbfedfe17fffffff7ef1e3fdbfedf84fd0bfffffffbf66cdfedff6f3973f1fffffffdf8000ff6ffb1000100
  | 98 => 0xffffffff23fcafff9427ffe252ffffffff7efdfbfdbfedff6ffebfffffffbf7efdfedff6ffb7ff5fffffffdfbf7eff6ffb7fdbffa
  | 99 => 0xffffffffffe3c7fffffff09fa17fffffffff72f7fffffed8d5d9ffffffffff8001ffffff2000201ffffffffe7ffdffffc6ffffee7
  | 100 => 0xffffffffffffffffffffffffffffffffff80fe03ffc801fff0203fffffffc07b01ffe400fd78101ffffffffffffffffffffffffff
  | 101 => 0xfffffffffe0007fffffc8000807ffffffffe7603ffffecdaf0603ffffffffdfffbffffaffffffcfffffffffef300ffffd7f9c8180
  | 102 => 0xffffffff01fc07ff9003ffe0407ffffffffffffffffffffffffffffffffffffefdffffffffb7ff5ffffffffffdfdfffffffebffe7
  | 103 => 0xffffffffffdfbfffffffef7efeffffffffff0003fffffe4000403fffffffff7ffdfffff6ffffff5fffffffff7fffffffeeffffeff
  | 104 => 0xffffffff000007ff90008000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff77f7f
  | 105 => 0xffffffff0bfc3fff9167ffe05effffffff84fe0bffc8a1fff0263fffffffc0ff03ffe409fff810bfffffffe03f80fff2007ffc080
  | 106 => 0xffffffff54a947ffb29994c9e17fffffff80fe03ffc801fff0203fffffffccff33ffe58dfff8d0ffffffffe23f88fff2427ffc282
  | 107 => 0xffffffff23fcafff9427ffe252ffffffff912257ffca125091097fffffffc07f09ffe400fff8141ffffffff12242fffb285942818
  | 108 => 0xffffffff73fdefffb637ffeb73ffffffffb8fee3ffdb09fff5b0bfffffffdc3871ffed846c22c85fffffffe89124fff61130891e0
  | 109 => 0xffffffffa14287ffdc02e016007fffffffd5ff5fffeeb3fffb2f7fffffffe2448dfff650b285071fffffffeeddbdfff6d7b6bd7e7
  | 110 => 0xffffffffc18307fff803c01c207fffffffffffffffffffffffffffffffffeaffaffff759fffd97bffffffff56ad7fffbacdd66c3d
  | 111 => 0xfffffffff1e3c7fffe13f09f217ffffffff7efdffffef7f7bf7f7ffffffffffffffffffffffffffffffffff9b366ffff3979cb9f8
  | 112 => 0xfffffffffdfbf7ffffdbfedffd7ffffffffdfbffffffbbfddf9ffffffffffdfbfbffffaffd7ffcfffffffffe3ff8ffffc27fffec2
  | 113 => 0xfffffffffe143ffffffc8b209effffffffff080bfffffe4500463fffffffff8103ffffff204820bfffffffffc000ffffff9000100
  | 114 => 0xfffffffffe44affffffca12292ffffffffff0003fffffe4000403fffffffff9933ffffff2c68e0ffffffffffc408ffffff9210302
  | 115 => 0xffffffffff56bffffffeeb369effffffffff891bffffff650a4e3fffffffffbb7bffffff6d7afcffffffffffdcbdffffffb635767
  | 116 => 0xffffffffffe3c7fffffff09fa17fffffffffcd9bffffffe72e7e3ffffffffff8f1fffffffc27e85fffffffffead7ffffffdd66d3d
  | 117 => 0x1fffffffffff80fffffffffc180
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x61d4c803
  | 3, 0 => 0xe2691fed249e3a54c804e269230b84e269212d24e269212bf4e26bd8cb64e26918eb64
  | 4, 0 => 0xe26918cb54a2f1349057031d789a494a2cdabc4d25a20ae05e2691c2a23caf1365885f2a5789a48c22cdcbc4d255618e05d2585d4e03aaf1348b54a9d5789a4b5c15c0bd1d26217ca95e26918cb654ad86b8ea68201799a49e43dc0bc4d24f212c35e76927905702f13490651195789a4b8c557eba4c73a952805e26922e8b3d2f13495593af97a1a49e4997cba49e415c0dd5e5e9279275f2f37493c93af56c35c752a4eabc4d262212e05e24f2428b3d2f3f493c8ab0d789a473254eabc4d25c60acb5
  | 4, 1 => 0xe2692b315682f5278ea53201789a4b5c5586bc4d2621fee05e26918cb53aaf136d3c93af9789b99e415b2bc4dccf22ac15e2692c905682f4b493c81b81789c0c0af952b84bf3a9a0805e269252b531af12ab0570361789a463ad500bc4d24a528655e2691ccc631af2e790570361789a46322cdabc4d25420ae05d2611d4e03aaf134955702d9789a484a54cabc4d7c15c0c65e5e9278e05b2f2f493c82381789a4aac15c0bcbd25560ae05e2691c2d231af1348ea691d5789a4b8c55a4bcbd24f20ae05
  | 4, 2 => 0xe2691d4cd402f1278d85a9d5789a472a54f4bc4d24f174a95e26918eb531af13495587b817097e9e2f952bc4d6cf20ae05e2691d4d33aaf134988682f9789a49e35928bc4d23196c635e2691c2a03d2f1348b54d9b9788d8632d4c6bc4db4f20ae05e2692e31e5f2f2f5f3c82b81789a49e34928bc4d25562ac35e6e9279056faf1348e4511b9797a49e45586bc4aab616a805e26918cb531af2f48c65a98d789a4b8c3d96bc4d2425d4cb5e2691cc9b372f13495580381789a463250cabd4dde2152805
  | 4, 3 => 0x397afaaba9c0bc4d25ae4ebe5e2692c9275c2cf249215f2a5789a4b243da0b3c9248528805
  | 5, 0 => 0xe25fa78ea549e9afd619e3a95280600712b8ea68201789a49e49d78806d24f248ea68201b89a49e455a0656e2692790f702a5b89a4753818c756e2692e2ea5f255af75c9e3a952806e255642ea54a01b499ec438552806e26927915549b5b89a4aac0152806d24d5d4c654a01a78fa7cba952806e2692ab0575381b89a49e2d552756e2692c8ea549d5b89a4ad3a952806e2692792770251b89a49e43552806e2692a2ea7018db493c82b7152806e269278ea619d5b89a49e499288069e371b0b554a01b89a47534198806e259242ea549b9b89a19e48516806e24f25cea68201b89a4aaba9c0806
  | 5, 1 => 0xe2691c2d254a01b89a4b8ba996756e2692790565aa5b49719e3716a806e2691d4c64a201b89a4d0c5d16806e269310be549b9b893c9743152806d24f22ac3612a5b89a4b53a952806e269279055f2a5b48ea6e31952806e2692c4ea549d5b8991c33a952806e24f1b0be5aaa5b89a49e3a9c0926e269279057018db89a49e45586946e24f1c0d85a98db89a4b5ba952806e5e9279057018db49849e41552806e269279265f2a5ab93c7537152806e2692e2ea4ea01b895ca73a952806e2692c8ea549e1b89a4b8ba944806e26bf493c82b81b497b7531952806e269278ea501e9b89a4b5ba9c0946
  | 5, 2 => 0xb0cf242ea54a01b89a4b8ba936806e2555d4e06c201b89a49e3a9c0946e2691d4c65f2a5b89b9d24f20ae06e2692aaea40131b97af9e41552806e2691d4e06318db89a49e2f96ca96e2691d4c754a01b89a4beba92a756e25e278b554a01b89a49e3816c636e25ced0ea54a01b89bbd262152806e5e91d4e06318db493c9243152806e2692e2ea65201b89a4b8ba940806e257278ea5f2a5b89a49e3a94c806e269306ea68201b895c9e3a9c0636e269279047018db89a4b8b992a806e569288ea54a01b89a49e45552796e269278ea6998db49749e3a97ca96e2692ab057018db499e9e49d16806
  | 5, 3 => 0xd267ae2ea4aa01801c4d23a92c805e257278e654a01b89a4c1c3152806e26927938459b5b89a4b8ba996636e269282ea54a01b89af9e41152806d25c648ea4aa01b89a4b8c552a656e2692790954995b89afaa3a952806e264a78ea51201b89afaac1552806e269278ea5f289afd3c7537152806e25fa9cea54a01b89a49e415c08b6e269278d05aa01b893c82aa5005b600712fcea6820174964b0ba952756d261278ea51201b893c93c8528806e25c5d4d863201b89a4c42f96ea96e2691d4d3549b9b89a4b8ba934806e24f242ea549e9ae361ae3a952806d24a648ea54a01b89a494c5552656
  | 5, 4 => 0xe269306ea6a201b89a494ad552806d24f1d4e06e98db89a49e3a97c9b6e269278ea701adb89a4b8cf21ee06e5e92a0ea54a01b89a49e425d4e06e26928aea54a01b89a482b818ca96d25a2c2ea54a01b89a4b8ba97e806e25a1d4d854a01b0d84bf3a952806d24f254ea54a01b897e9e3a9c0636e25e2e2ea4aa01b89a482aa5005a6e2693113c70251b89a49e4557ea96e26922eea549e9b097e9e3a952806e2692d7274a201b493c92415528069e4d642ea54a01b89a47331952806cbd7278ea54a01b893c93c857ca9675371b0c654a01b89a4b03a9a0806e24f20ae06c18db89a4b243d52756
  | 5, 5 => 0xe2571d4a9401d5b89a49e49d28806e2691d4c65a98db4964b0ba9a0806e2692e2b54aa01b89867536152806e2692790568201b89a49e41552406e269340ea4fa01b89a475381366e6e269278ea549e9b896475361526e6e2693070554a01b89717532d90806e2693110754a01b89a4c438952806e26ce790f54a01b89a49e3ad528060072f493c82b81789a49e3a9a06d6e2692c10c54a01b49247531952806e26922ac654995b893c90ba928806d25c6c2ea4da01b89a49e43952806e24f1d4e06c251b89a4b8c7916806e23a9c0d86318da79217537152806e2572791554995b89a494c9d16806
  | 5, 6 => 0xe2692792747a01b89a49e4e128656e269278ea6f251b498d9e41552806e269230ea549b9b895c7534152806e2692e2ea63a01b899b9e3a9527a6d265278ea54a01b89b39e3a9c0756e2692790f54a01b89a49e39936806e264a0cea54a01b89a49e3a9aa806d25b6c2ea54a01b89a49e4c116806e26be78e05a98db89a4aaba9527a6cbdfa78ea54a01801c4d25560ae05d2586aaea54a01b893c90ba9c0636e2622fd3c5f2a5b89557536152806e269279056caa5b4971b0ba9c0806e2692791551195b89a49e3a9c0746c24f242ea54a01b89a49e401c0636e2692791560aa5b89a4cd391526e6
  | 5, 7 => 0xe2692ecea549c5b097e9e2a516806e269279156198db89a493b1916806e4ea678ea54a01b497bb23a9526e6e26918cb554a01b89a4b8ba9a4806e26beaaea70201b89a49e4e16a636cf5fa78ea54a01b89a4b5ba97ca96e2692c8ea5c2a5b895c9e49d16806e26be790054a01b895c9e2d552806e2691d4d154a01b89a4aaba9c05f6e26be790575381b89a49e455a4a96e269278ea701d5b89a49e39144806e269252ea549b5b89a4a23a952806e269310d045a01b89a4c438544806e26927915549d9b89a4aac3d52806e2692790c549b5b893c6c2d500636e269279056fa01b89a49e3a9c0646
  | 5, 8 => 0xe2691d4d04da01b89a49e30d28806e269278a9459e9b89a49e43d527a69e49242ea54a01b89a49e3a8c6586e26e7493c8ab0db893c8ab616aa96e2691d4d050201b89a49e455526c6e5e9278a940165b99a4b23a952756e25f9d4d054a01b89a4b8ba938806e8713493c93af9b89a4753818e636e269278fc5f2a5b89a4b8c152a806e9f1349885f2a5b4984b8ba940806e269278ea50a01b097eb8ba952806e2692d0ea7018db89a47528100756e269276ea701d5b897e752a500756d26127915549e5b89a478b1952806e2692a30554a01b89a4aaba9c0756e2692c8ea549cdb89a4b8c55d4cb6
  | 5, 9 => 0xe24f1d4e06c1d5b89a4aaba97ca96e2692aaea7018db89a49e49d22806e2511d4d854a01b89a49e3a954806d265a78ea54a01b4984b6ba952806e2692790f54995b89a4aaaa500596e2692b2ea549d5801c4d238952805e26dad6ea54a01b4988c23a9a08069e4d5d4d854a01b95a49e3c552806e5e92aaea7018da793598ba952806e262e78ea54a01b4984aaba952806e2691d4a2401b9b493c92455526d6e23a9b0d063201b89a4c0cf17ca96d2612e2ea70201b493c9222d006d6e26930cea7018db8992b23a9526e6cf4f242ea54a01b89a4c4455a0806e26932aea549ddb8fa79e3a952806
  | 5, 10 => 0xe26da78ea70251b89a4b4ba952806e2692c8ea681d5b89a49e41544806e5ebeaaea54a01b89a4b8cf24ebe6e24f1d4d84a201b89a49e43dc0756e24f262ea4a201b973c752a5005b6e2692c8e6549b9b89a49e3a9c08e6e2692e2ea4c201b8ba59e3a952806e2692aaea701b9b91a89e3a9528069e3a9b8d854a01b89a4b5ba92a806e66ce78ea54a01b89a49e41552796e26920ac654a01b88d8632d552806e2692d71554995b89a4beba98c636bdcf1d4d854a01b89a49e4556ca96e269278b54da01b89a49e455aca96c25fa791554a01b895c9e41552806e2691d4c6549b5b89a49e35916806
  | 5, 11 => 0xe2692b2ea68201b89a49e3816ca96e2555d4e06c18db89a49e41540806e2692ab0254a01b89a49e2e552806e269278ea511e5b89a49e49d7c946e269278ea701a1b89a4aacf20ae06e2693110954a01b89a4aac15c0a96e5e91d4a940169b895c9e3a944806e2692792746201b89a4b8b196a806e24f1d4d85f2a5b893c75381b06360071348c65a98d7893c98ba9c0636e2692d71575381b8955752a5005b6e5cf1d4e06c18db89a4aab816a806e26927915549e9b89a49e415c0a96b0d71d4a9401b9b89a47533152806e2692a0ea7018db4948752a500436e269294ea68201b97a49e415c0a96
  | 5, 12 => 0xe2692d10c54a01b89a4aac15c0806e269278e05aa51b493c993a952806e26918cbe5aaa5b89a49e40dd4e06e2692ab1575381b89a4703196a636e269320e154a01b893c82b81b0a96d25ee78ea7018db89a4c63a952806d24f266ea54a01b89a49e4c168806e2692e2ea4b201801c4d24f152675e269279155499db89a4a23a9c0636e2692faea4d9b9b89a49e3a9a4636e26927915549a5b97a49e415c0806e23a9aec554a01b89a49e2a528796e269320fe54a01b893c7336152806e2691d4d063a01b3d9b9e3a952806e2692c8ea6818db89a4b43a9a0806e2692ab1554995a792490aa516806
  | 5, 13 => 0xd25ee78e654a01b89a4aaba9be806e269278ee54a01b89a49e380c6596e2692d70554a01b498daaba952806e2692ecea549b9b89a4aac9d16806e2692aab554a01a91479e3a952806e269278ea65a51b89a4c45c57ca96e269342e150201a792490c5552806e369a78ea54a01b89a4aaba986806e269278be549b5b89a49e3c552806e2692791e4a201b893c8ab6152656e24f2631554995b89a4c838d52806e269310d05a201b89a4b249d166e6e2692c8b5549b9b89b69e49d28806e26931f0554a01b89a49e3fdd4e06c4612fce154a01b89a49f3a952806e2692791f45a01b89a4aaba9a0806
  | 5, 14 => 0xe2692c905549b9b893c93b6116806e24f2632745a01b893c6c2d552806e24f262b554a01b89a49e399c0636c25f9d4a9401b9b893c97ba9528069e3a9c0dc6c18db49759e3a952806e26927aea54a01b89a49e415c0946e269278e0459b5b89a4753812a756e26920ae06318db97af9e3a9c0636e2692c8ea549c1b89a49e2f952796e269278ea681e9b89a4bb3a96ea96e24f1d4d868201b89a4b441552806e269278ea6b18db4983b0ba952806e26920cea51201b89a4aac3152806e269310e1549e9b89a49e415c05e6e2692791e5f2a5b898870b6152806e269278e5549e9b89a4b8cf20ae06
  | 5, 15 => 0xe56aa78ea54a01b89a4683196a806e264a791554995b89a475380c65a6e269152802d165b89a4b8ba9a6806e2692b315549b9b89a49e2d952806e24a5d4d854a01b89a4b43a944806e24c652ea54a01b89a4753818c946e2692b6ea549b9b89a49e431527a6e269279275c201b89a4963a952806e269334ea68201b893c8636152806e2692c8ea549c5b89a4aac1552806bdde278ea54a01b89a49e3196a636e26918cb55498db89a4d0cf17ca96cbe4a78ea54a01b893c78b6152806e24f1d4e03196db89a4b5ba944806e2692790f68201b893c54a00b6596e2692c91575341b89a49e49d167a6
  | 5, 16 => 0xe269278ea682f9b89a4b8c3d2a806e269278e04a195b89a484ba92a806e26927905549e9b89a4b43a936806e2691d4cb549d5b89a4632d500636e2692d6ea70201b89a4aaba9448069e3a952802e16db8992c4385528069e3a992c854a01b89a4c4385c0636e269310ea701d5b89a4a841552806e2693350654995b89a4c45c62ae06e269288f154a01b89a4b8ba92a7a6e2692c8ea511b9b89a49e3a944806e25c5d4d84aa01b89a4aaba952796abd5a78ea54a01b89a49e3816a756e2692c8ea701d5b89a49e49d7c636e269342e54aa01b89a49e2f972a96e269288b554a01b89a49e39952756
  | 5, 17 => 0xe2692e33c8ab0db89a494ba9c0636e269310b854a01b89a48ab196aa96e269310ff54a01b89a49e46116806e7eda78ea54a01b89a49e4317ca96e2692790c7018db89a4aab816a6369e3a984c054a01b89a49e3c5c06369e47236ea54a01b89a4753818e806e2692aaea50201b89a494ba928806e2692793047a01ac961ae3a9526e6e269278e05a98da79279248516806b0d7278ea54a01b89a4cd38552796e269278ea54a05b88ea54a00b65a6
  | 6, 0 => 0xe257278ea722a500fa49e3a9b8a9401edf493c752a5005d2e380389a4b23a952756d24f1d4e16e2a500fa49e3a996c954a01f89a4c8555d4a940380349619e2a500386e2692790f54a00eafc4d25c6beea54a01c013c75371528002b002b93c752a500006e2692c8ea54a8cdcfa4cf5c678ea54a01f89a49e43214a9403f134986752a53e807e269278ea54a3900fa49e3a9c0dc4018dc01c49e36152801c3713498870aa500487e2e9278ea54a0014fc4d24f1d4a93a995f89a4aaba95280373f13493c7538152317e2692791154a00cafc4b0d7278ea54a01f89a4c438552802a3e23097e9e3a952807e269279277525100e00e2692aaea70201b89a4cd4f22aa932bf13493c7e2a516807
  | 6, 1 => 0xe26929d39752a500fc4d25b278ea54a01f89a49e3a95299403f12f1719e3a952807e259278ea6c2a500fc4d2555d4a951a01f89a49e3a9a080243f13493c95ba952807e269278ea54a0044fa4c24f24eea54a01f89a4a83a9528031bf127921752a5007f7e269278fc54a009afc4d24f1d4d040151f89a4b23a9528b373f13493c752a500447e26be78ea702a4c6fc4db4f1d4a94a201f89a4d0cf1d4a040380348ea632a500006e269306ea54a0090e009e3a9525402801b89a1bf4f1d4a9403f13493c87ba952807e269279278aaa500fc4d2619d4a951a01c01c4d24f22aa936b713493c85ba952807e269310e154aa100fc4d268e791554995f897e9e3a9c0a9403f134983752a500547
  | 6, 2 => 0xd258678ea54a00c6fc4d25c6791575381f89a49e455d4de54bf13113c7536152807e2692791554a50cafc4d266a78e454a01c01849e3a9528002b7134955752a516807d24f1d4dc54a5500fc4d23a952802e969f893c75361528031bf13494e752a52a80700713496b752a500dc4d24f20aa9400bdf89a49e3a952800b3f11d4e06c31952807e2692d715752a500fc4d24f1d4a940181f89a49e3a9a0a8403803893c90ba952546e269278b554a0072fc4d24f1c0be5aaa5f89a4cd621c2a940380389a482aa500216e25f6f13c752a500e00e26927880240e1b4964b0cf1d4a9403f13493c93ba9c06379e49e4921752a500fc4d260678a945a01f493c9cba9b8a9403f13493c7538136807
  | 6, 3 => 0xe2692df3c7538100fc4d24f2770554a01f89a49e2d552a8403f13493c752f9527b7e26931115832a500e00d24f24f2445a01b89a49e49d1680243f13493c752a500687e269278ea54a7900fc4d2556790554a01f89a49e3a952803ebf13493c5aaa500487e269278ea701ecc6e00e25fa78ea40121801c49e3a97ca902b713493c75385c0637e269278ea4aa5100fc4d268f10e154a01f89a49e49d16802a3f1349889e3a9527a7e269278f154a0072e00e24f1d4e031815b89a49e2d552802a3f134981b8ba95280700691d4dc632a500da4c458678ea54a01f49849e3a952803dbf13493c752c552807e26930771752a500fa49e4e248ea54a01f89a49e4e22aa932b80389a49e415c0636
  | 6, 4 => 0xe2692790c54a0090fc4d25c6792745a01f89a19e485d4a940380389a4b8ba940806d24f22aea7037152fc4d25c678b554a01f89a4b8d91d4a9403f13493c8abf152807e24f242ea702a500e00e25fae2ea54a01b89a49e3a952800f380388ea5495042056e2692790c54a00a8fc4bf4f1d4a940029f89a49e475d4a9403f13493c9cba97ca97e2692e33c7530d00e00e26927915549e5801c4d24f0a8481c371349a39e3a9a0807e24f1d4d854a00dcfc4d24f1d4a9400b1f89a49e4e5d4e031bf13499f9e3a952807e269278ea54a0096fa4afd7678ea54a01f89a49e461d4a9403803895c752a500216d24f248ea54a0042fc4d24f22aa932885f89a4753196aa9403f13493c93aa116807
  | 6, 5 => 0xe2693013c752a500fa4b0cf1d4a951a01c013c75200900500371348ea6e31952807e2693473c93a2d00fc4d268e78b554a01f8da49e3a952800a3f134968752a5007f7e269278ea54a7500fc4d25c5d4954003df89a49e3a952a2403f134988b8ba952807e26be78ea70200c6e00e26be790554a01b89a4b459dd4a9403f1349719e3a9be8070071349717526d00dc4d25c5d4e063201c01c4d24f1d4e04a3713493c752a500277e2692792788aa500fc4d24f218a954201f89a49e3a9528036bf13493c8aba9c0947e269278ea54a9500e00e2691d4e06318db89a49e3a9a0801c3f13497d9e2d55280700713493c75380badc4d24f1d4be54a55f89a49e3a9c0632fbf13493c753812a637
  | 6, 6 => 0xe2692e2ea4aa0090fc4d25562aea54a01c01c4d23a9528005b71349409e3a9528070072f4955752a500dc4d24f1d4a940141f89a49e3c1d4a9403f134964a73a952807e2692e2ea4aa00a8fc7d24f1d4a94006dc01c49e485d48024371349999e3a952807e269278ea6820078fc4d24f1d4a9401f1f89a4c1ba9528010be92c33c752a516807e2692d0ea54a8100fc4d25a1d4a940049f89a4c0cf22aa940380389a4b23a9a0806e24f1d4d854a2d00e00e2692d0ea54951b89a4b8d81d4a9403803493c5495070006e269278ea54a0054fc4d24f24f2445a01f497bb24f1d4a9403f1349648aba9526e7e269278ea54a002efc4d24f1d4d040195f89a49e3a9528011bf13498a9e3a952807
  | 6, 7 => 0xe2692790c54a0070fc4d24f1d4a940049f89a49e3a9c0a9453f13493c752a5000c7e2592b8ea54a00dcfc4d24f1d4b854a01f893c90ba95280123f1349889e45152807e269278ff752a500fc4d26862eea54a01c01c4d24f1c0631c37134964753a1526e7d24f24f24752a500fc4d7cf1d4a94017df89a4c4539d4a9403f13493c82c0552807e2692791561aa500fc4d2591d4a93f9b9f89a4b8ba9509540380349849e2a500386e2692793893a2d00fc4d24f270b554a01f89a49e3a97aa9403e9278ea61b09528070071348a9400e042c00e269310ea68201b89a4d1cf218a940380389a4aaba952806e26927903752a500fc4d2669d4a9401b9f89a49e3a9528037bf1349439e3a952807
  | 6, 8 => 0xe2693113c8aaa500fc4d24f1d4a94d201c01c475200902102b71279218bba952807e269278e05aaa4c6fc4d2555d4e854a01f89a49e455527b32bf13493c862a500657e2692790554aa100fc4d25f6e2ea4aa01f89a49e3a9529b403f137ba49e3a952807e269278ea54a00e6fa4c259278ea54a01f89a4b43a9c0a9403f13493c752a526807007134986752a4a8dc4d2555d4a9401fdc013c923a9528002b003893c8aaa4ca05600612fd3c752a500dc4d24f24e8b40085f89b1d24f1d4a9403f13493c5aaa500217e2692790554a0090fc4d24f1d4a9401e5f89a49e459d4a9403803897e752a500216d267a7927752a500fc4d24f1d4ca54a01f89a49e3a952a0403f13493c82aa500547
  | 6, 9 => 0xe269278ea5f2a4c6fc4d262278ea7018df89a4b8cf20aa9403f13493c752a5003f7e257278ea54a00a8fa49e4e648ea54a01f89a49e4e62aa932bf1348ea632a50039700713494a7520086dc4d24e252ea54a01f89a49e2a500632cbe9311849e3a952807e26929b3c752a500fc4d268ee2ea4aa01f89a49e3616aa940380389a45495070216e269278ea54a0010fc49e3a9b0c654a01f49849e3a9528031bf13493c752f976a97e269278f7752a500fc4c959278ea54a01c01c4d2555d4a92a300389a49e22d00246e2692c93c752f952fc49e47a36ea54a01f89a49e3a952800c3f13493c752a500077e269278ea54a2500fc4d2591d4a94d9b9f89a4b24f1d4e031bf131183bf3a952807
  | 6, 10 => 0xe269279057538152fc4d2619d4e054a01c00ea54a004205003713498870aa5007b7e269279277534100fc4d268e790554a01f89a49e3d5d4a9403f1279157536152807e2691d4c654a0090e00e2692d0ea40121b893c98c55d4a9403f13493c7532d52637e669278ea54a00eae00d24f100481c001801c4c4385528002b69278ea6e2a546807e2692c8ea702a4dcfc4d24fe78ea54a01f89a47531952802a3f13493c862a51e807e2693433c752a500fa49e491d4a94aa01f89a49e455529532bf134955752a500187e269278ea54a004cfc4d25c5d495400e1f89a49e41552802f3f13493c752a520807e264b113c752a500fc4ae4f1d4a940121f89a4aaba9529b403e92e364b0ba952807
  | 6, 11 => 0xe2687373c752a500fc4d23a95295401d5f97af9e3a9528031bf134955752a500627e269278ea68200f6fc4d259278e654a01f89a49e41552802ebf12fb5c9e3a9528070071242ea54a0042dc4d24f270ea549b5c01c4d24f24e94403003893c7534100056e266ab93c752a500fc4d255678ea70201f89a49e49e2a94403f13493c82aa500387e25c6b93c752a500fc4d2555d4e054a01f89a49e3a97ca9373f134964ae3a9526e7e269272ea54a00eae00e269278f440121801a4b2585d4a9373713493c75380dc637e2612fd3c752a500fc4d23a98ca954201c01c4d24f1d4a93d371349717525500657e269278ea6d2a500fc4d869278ea54a01f89a49e3a94694403e92c33c8aba952807
  | 6, 12 => 0xe2622fcea54a00dcfc4d268dd4c654a01c01c49e2d5528002b713493c752b552807e269306ea54a5500fc4d24f1c0b54018dc01c4d2619d480243003893c7536152546e26ef493c752a500fc4d24f24eea6fa01f89a49e3a97ca951bf13499d9e3a952807e569278ea54a0072fc4d24f1d4e05198dc01c4d24f21ea9403713493c752fd5280700692d0ea54a0000c00e2692c8ea37121b893c753a1b0a9403f13497d7531952807e2692953c752a500fc4d24f1d4ce54a01f89a4c45c5528b403f13493c82aa500657d261278ea54a8d00fc4d266a78ea549e5f89a49e4155294403f13493c752a500777e2692c93c752a4eafc4d250a78ea54a01f493c7e3e9d4a9403f13493c54a2d006d7
  | 6, 13 => 0xe269278ea54a00d4fc4d24f20ae05498df89a47531952801c3e92c33c752a536807e269278ea5f2dd52fc4d24f1d4a9400adf89a49e3a9a0cf403f13496b9e3a952807e269278ea54a00e4e00e269100481c085b89a49e479528b403f13493c93c3152807e26beaaea54a00c6fc4d266a78ea51201c01c4d2555d48024300389a49e49d7ca96e269278ea54a0014fc4d24f20aa940085f89a4bccf1d4a9403f13493c752a500247e269279087538152fc4d24f1d4e04598df89bcd262278a9403f13493c93a2d007b7e269278ea582a500e00d24f248a9400e1b89a49e2d552803dbf12b93c752a500387e257278ea54a0028fc49e3a952803196dc01a4b0cf1d4a92a3003893c93a2d00056
  | 6, 14 => 0xe269278a945a00f2fc4d264e78ea54a01f89a49e3a952a4403f13493c752a5004c7d2606ff3c752a500fcbd24f1d4a940185f89a49e49d2a8b403f13493c5aaa52a807e2692790c54a00f6fc4d24f1d4d0401d5f89a49c3a98ca9403f1348ea632a500657e2692c8ea722a4dcfc4d25c63cea54a01c01c49e431528002b713493c812a500637d25927924752a500fc4d2592791554995f493c93c91528b403f13493c793a95280700692c8ea549b800c00e269278ea701d5801c4d24f1d454243712fd3c752a500487e26925327752a500fc4d24f2732745a01f893c93481d4a9403f13493c9cad552807e2692933c752a500e00e269288ea54a01b895c9e3a9528032bf12fd3c752a500547
  | 6, 15 => 0x713493c6820070dc4d24f1d4e06318dc01c4c45f9c2a940369311849e2a516807e2691d4e0632a4c6fc4d24f1d4a94ba01f89a4b23a952803abf13493c752a5007e7e269278ea54a00a2fa4b0cf1d4e754a01f89a4b8cf1d4a0403e933d889e3a952807e266afd3c752a500fc4d24f1d4c154a01f89a4b8ba952a0403f13497193ba92a807e269278ea54a0004fc4bf5c678ea54a01f89a49e3a952800abf13493c752a500557e2693433c752a4f4e00d22a5003810801b89a4752a500632d38034955752a500006d258678ea702a500fc49e3a9bcd754a01f49889e491d4a9403e927924752a500637e2692791554994c6fc49e3a9c0d854a01c01c4d23196aa940371279317538152807
  | 6, 16 => 0xe269278f1752a500fa4c4612e2ea54a01c01c49e3a9b08024371349689dba952807e2692792782aa500fc4d24f268ea54a01f89a4d0cf1528b403f134983b23a952807e269310e154a00c6e00e269278ea400f1b89a4c43a952803abf13497175255007b7e2693133c752a500fc4d24f22ae05aaa5f89a4becf1d49b403f13493c82bf95280700712b8ea54a00dcdc4d260f04ea54a01f89a49e4c1d4a9403e927924752a5006e7e26927915549b8cae00e25c5d49540015801c4d23a952800e37134988b8c5552807e2692e33c7526d00fc4d24f1d4a941201f89a49e3a9528009bf134971752a536807e269278ea702a528fc4d252e78ea54a01f89a4cae0dd4a9403f13493c8aaa5006d7
  | 6, 17 => 0xe269278ea68200c6fc4d24f20ae154a01f89a49e3a95263203e927924752a546807e2692791554a8ccafc4d23a9c0d063201f89a49e3a9528005bf1349719e3a9c080700712790554a000adc4d24f1d4a940199f97a4aacf1d4a9403f13253c8aba952807e2692791e8aaa500fc4d24f1529440195f89a49e415c08031bf13493c752a5002d7e269278ea54a00ece00e269278ea7018db89a4c1ba9528031b802792490ba952806e24f242ea54a0090fc4d24f22aea7018df89a4b2cf1d4a9403f13493c752a5002f70072f493c75380c6dc49e485d4a940151f89a4b23a9a0a940380349619e3a900486e2692f93c752a500fc8d24f1d4a940091f89a49e3a958a9403e93093c8aba952807
  | 6, 18 => 0xe2691c0c65aaa500fc4d24f1d4e87018df89a493ba98ca9403f13493c8aaa500797e269278ea54a0074fc4d260dd4a9401b9c01c4d23a9525410b713499a833a952807d25ee78ea702a500fc4b8cf242ea54a01f89a49e3a9868031bf13493c8ac495265700713495575380c6dc4d669278ea54a01f89a4b24f24e8b403f1349649e2d552807e26927907752a500fc4d24f1d4d95498df895c9e49dd4a9403f13493c752a51480700692e361752a500da49e49e491554a01f89a4c33a9528005bf13493c943a952807e269279157532d52fc4d25ea78ea54a01f89a4a23a9c0a9403f134976b43a952807e269278ea692a500fc4d24f20aa9401edf89a4aacf1d4a9403f1349887534152807
  | 6, 19 => 0xe2692bd3c752a500fc4d24f1d4b254a01f8959ab4f1d4a9403f13494a752a500437e2691d4c654a00f6fc4d24f1e6ea54a01c013c75371b0a940369311849e45552807e269278ea54a0008fc49e49242ea54a01f89a49e3a9c094403f13493c7537d00637e2691d4e063200c6fc4d25b676ea54a01c01cbd7cf1d4a940369295489e3a952807e2692e34a752a500fc4d255676ea54a01c01a4a44f1d48024371349769e3a952807e2692790554a00befc4d25c6c8ea549d5f49849e3a952803cbf1349717525500757e2692790554a5500fc4d25c676ea70201f49849e3a952a0403f13499c9e3a952807e269278f654a0082fc4d24f24e8b4018df89a49e2d5528031b80349849e3a952546
  | 6, 20 => 0xe269278ea54a0072fc4d24f1d4e05f2a5f89a49e3d15280243f13493c752a50011700711d4d854a0042dc4d25a1d4a954201f89a4bbcf1d4a940380389a4a63a95254600713493c82b8152dc4d24f1d4d045a01f89a49e3a97ca91fbf13493c752a5000f7e26927936752a500fc4d25a1d4a940121f89a4a34f1d4a9403f13493c82ba952807e24f1d4d85aaa500e00e2692e295400e1b89a4d0cf22aa9403f134968752a500547e269278ea54a00d8fcbd24f20aea54a01f89a49e3a952800cbf13493c93a2d006e7e269278b554a00dcfc4d2622c0ea54a01c01c4d262278be54b713493c752a5001f7e2692790c54a00c6e00e25f9d4a9401b9b89aed24f1d4a9403f137da49e3a952807
  | 6, 21 => 0xe26934768752a500fc4dae9278ea54a01f89a4b24f20aa9403f13496b752a52880700713493c5499454c00e2691d48024085b89a49e3a9aca9403f13493c8aaa4ca2a7e2692c8ea549b890fc49e3a9b8d854a01f89a4b8ba92a8031bf13493c93ba940807e2692c8ea549b8a8fa49e4922aea54a01f89a4b8da1d4a940380389a49e3a910806e25c678ea7036100fc4d24f1d4a9400d5f89a4aac15d4a9403f1349669e3a952807e2692e33c7520098e00e24f1d4e06c18db89a49e49d5294403e927924752a5006d7e2692c0ea54a00dce00d24f1d45424001b89a4b8d65d4a9403f13493c75380c6627e2692a2ea54a00c6fc4d24f1d4a940095f89a49e3a9528014bf1349a29e3a952807
  | 6, 22 => 0xe2692d0ea54a00e2e00e2691d45424085b89a49e3a9526e36bf13495b9e3a952807e269278ea54a0002fc4d24f1d4e0549d5f89a49e3a95287403f13497db23a9526e7e2692893c752a500e00e26918ca9400e1b89a4cd591d4a9373f13493c7338152807e2692fb3c752a500f3c75381b8d854a01f97a49e3a952802f3f13499a9e3a952807e270f493c752a500fc4d24f218a945a01f89a4c44f20aa9403f13493c89ba9c0a97e2692e0ea54a5500fc4d24f20aa94018df89a4aaba95280243f134988b8b9552807e2692b13c752a500e00e269278ea5f121b97a49e415528031bf134955752a500547e269278ea54a0006fc4d2455d4e0632a5f89a49e3a95298403f13493c7c3a952807
  | 6, 23 => 0xe26934755752a500fc4d23a98ca94018df89a49e3a95280253f134955a93a952807e269278ea54a00bafc4d25a1d4a940085f89a49e489d4e0403f13494e9e3a952807e2692c8ea549b870fc4d24f1d4a940139f89a4b23a9526e0a3f13493c752a5003b7e2693213c82aa500fcbd24f1d4a940175f89a49e3a95280213f134955752a5005e70069278fa752a4a8dc4d24f1d4a940051f89a49e3196aa9403f1349649e3a952797e269279157534100fc4d24f234ea70201f89a49e4155280373f13493c8aba952407e269278ea54a1900fc4d24f25aea54a01f89a49e3a952803d3f134971aaba952807e2692b33c8aaa500fc4d25560aa94018df89a4d1d91d4a9373f13493c7b2a500657
  | 6, 24 => 0xe269278ea54a007ce00e269278ea68151b89a4c44f1d4a2403f13493c752a500307e2692790554a2d00fc49e3a9b0a940121f89a4aaba952802ebf13493c753a1a0807e269278ea54a0078fc49e3a9b0a940151f89a49e3a952800e3f134955752a500387e2692792654a2d00fc4d5e9278ea54a01f89a4c438552803cbf13493c8ab8152657e2692a73c752a500fc4d259278ea51201f89a4b23a9526e32bf13493c93c55526d7e269310e154a8100fc4d23a9b2c454a01f89a49e4e1d4a9403f13493c752a500717e269306ea54a00fee00e269310e154951b893c7536152801cbf13493c93a2d006d7e269278ea54a5100fc4d24f1d4a942a01f89a4b8ba92a8b403f13493c752a4f2637
  | 6, 25 => 0x713493c7518c72c00e2692792745951b89a49e3a9528034b80389a49e2d552546e26925315752a500e00e2692791532921b89a4d0e21c2a9403f134955752a500217e25c678ea6c2a500fc4d2622e0ea54a01f89a4c4385c0a9403f13493c7538100757e269278ea572a500e00e2691d4be54885b89a4d0cf1caa940380389a475380c6216e26927915862a500e00e269278a9400b5b89bad24f1d4a9403f13493c8ac1952657e269278ea54a3d00fc4d24f1d4e05498df89a4b8591d4a9403f13493c75381001b7e269310a945a00dce00e269278a9400bdb89a49e49d7ca940380389a475255000f6e2692aaea54a00cae00e269278fc54935b89a49e3a9c0b531b80389a49e3c552806
  | 6, 26 => 0xe26927915752a4dafc4d24f218a9401e5c01c4d2621c280243713493c7dba952807e2692e33c87aa500fc49e3a9b0a9400e1f89a4cc4f1d4a9403f1349718aba92a80700713493c862a4a8dc4d24f212ea54a01f89a49e3a9528008380278a9400e00a006e26927910752a500fc4d24f1d4ab54a01f49489e3a95280243f13493c863a152807b2586b93c752a500fc4d24f1d4a04018df89a49e4ddd4a9403f13493c752a500337e269278ea7034100fc4d23a98ca945a01f89a4a23a952801cbf13493c93bd9528070071349717532d00dc4d262278a94a201f89a49e3a9c0dc31bf1349559e3a9c0637e2692aaea702a4c6fc4d24f1d4a942201f897d9e3a9b0a9403f1349719e3a9527a7
  | 6, 27 => 0xe2692ab27752a500fc49e3a9b0a940085f89a4b8cf1d4e03abf134968752a52a807e2692e2ea7425500fc4d26222aa9401b9f89a49e3a95280143f1348ea54a6d006e7e269278ea70200c6fc4d24f1e2e054a01f89a4c4385528005380389a49e415528060071278d85aaa500dc4d24f22b0554a01f89a4cd5c5d4a9403f13493c93c55c0a97e2692c927752a4dcfc4d2539d4a94013df89a4d0cf24e8b403f1279387536152807e269306ea54a00eefc49e4e262ea54a01f89a4752a54080373f1278ea6c2a500657e2692790554a00dafc4d24f24ee045a01f89a4bb4f1d4be54bf13493c9345552807e269278e05aaa500fc9d24f1d4a9400c5f89a49e3a9c0b3403f13493c8fba952807
  | 6, 28 => 0xe269278ea5f2a4a8fc4d24f1d49b45a01f89a49e3a95283403f13493c7b3a952807e26927915752a4f2fc4d2455d4c654a01f89a49e3a9528004bf13493c75380c654700713493c82aa4a8dc4d2622fce154a01f89a4a7cf1d4a9403f1349869cba9528070071349155499442dc4d24f20ae854a01f89a4aaba9c2a940380389a49e45586a96e269252ea702a500fc4d24f1d4e0318e5f89a49e3a95288403f13493c8cba952807e2692aaea70200c6e00e269278b540121801c4d25560aa9403713493c752a500457e24f1d4e06c2a4c6fc4d24f200a94018dc01c4c33a9528002b713493c863815280700713497175254a8dc4d24f1d4a940035f89a49e415d4e031bf13493c752bd52807
  | 6, 29 => 0xe269278ea59a0098fc4d25c678ea7018df89a49e3a952802bb80389a49e3a9523f6e269294ea54a00dce00e269278ea51201b89a49e3a9c0a936bf13493c93c5d16807e269279157528900fc4d24f1d4a9400d9f89a4c44f17ca9403f134955752a5005f7e269278ea54a00eafc4d24f1d8ea54a01f89a49e3a9a0b4403f134955752a52a807e269343717525500fc4ae4f1d4a9401fdf89a49e3a952802b3f134971753812a807e2692e36e7525500e00e2692790c40121b89a49e3f1d4a940380389a4752a4dc146e2692aaea71aa500fc4d24f246ea54a01f89a49e3a97ca9243f13493c76ba952807e2707493c752a500fc4d24f24e8b40091f89b7d24f1d4a9403f13493c75380c6487
  | 6, 30 => 0xe269278ea69aa500fc4e169278ea54a01f89a4b8d91d49b403f13493c75380c6387e269278ea54a000cfc4d262278f654a01f89a4c44f22aa93cbf134968752a500637007134964549b870dc4d268e78ea5f2a5f89a49e3a90063263f13493c9c3a928807e2693473c75380c6fc4d24f20aa940189f89a4aaba952803abf1369a49d3a952807e26927927752a4f4fc4d25a2c8ea54a01f89a49e4c1d4d0403f13494c752a5005470071348ea632a4a8dc4d24f20ae054a01f89a49e3a9c0632f3f1335929e3a952807e24f1c0d85aaa500fc49e49dd4d854a01f89a4becf1d4e031bf13493c77ba952807e24f26327752a500fc4d24f22aea702a5f89a4b8cf1d4be54bf1348ea7431952807
  | 6, 31 => 0xe26927930862a500fc4d26227915702a5c01c4d24f1d4b054b71349719e3816a807e2692fb3c732a500fc4d25c6c8ea70201f89a4b23a9526e31b80389a49e2a4a8386e26933983752a500e00e2691d4a940061801c4d24f1c0b531b713493c752a51a80700586b93c752a500dc4d25c678e654a01f89a4b43a95280373f1348ea7031952807e2692793875380c6fc4d24f1d4be54a51f89a4b8ba9ca95403f13493c75380ca637e269278ea54a2880fc4d24f1d4a9400b9c01c4d249d168010b00389a49e415004860071348b554a0042dc4d2565d4a9401b9c01c4d255552801c300389a4752a500126e269278ea7018cbafc4d24f1d4b354a01f89a4c45c5d4a0403f13493c54a00ba597
  | 6, 32 => 0x71349719e4555265700713493c54a0066dc4d24f1d4a953a01f89a4c84f1d4a9403f1349717532d52807d24f1f4ea54a00a8fc4d24f1d4a940039c01c4d23a98c80243713493c752a5003d7e269278ea54a0080fc4d24f218a9400b5f89a49e3a9528024bf134988aaba952807e2692aaea54a00c6e00e2691c2a940029b89a4c45c5d4e0403f13493c8aaa4ca487e269278ea5f2a442fc4d25ca78ea54a01f89a49e45552652a3f13493c7eba952807e269278ea7018c42fc4d25f678ea549d5f89a4b2555d4a9403f137fa4c43a952807
  | 7, 0 => 0xe269278ea54a00c6628e269343889e3a952808e269278ea742a546808e2692c95c9e3a9528080000389a49e20090386e2693113c753815280800692c9619e3a952807e2692fb719e3a952808e269278ea54a0090388e269278ea54a8d007f8e269278ea702a500638e26929d3c752a500548e2692c93c7539d52808e269278ea54a00a8388007134927752a500217e26927915893a95280800713493c752a4dc547e2692c93c753815280800713493c93c5552807e2693473c752a50048800713493c54a00703170069278ea54a55000070071348ea54a00421d70071348ea54a00421a7e269278ea742a5006e8e2693473c752a500548e269278ea54a0090438e2692e33c752a550808e269278ea54a00fe6e8007134971752a52a807e26927915752a546808006927939752a500007
  | 7, 1 => 0x713493c752a4a84d7007134971b23a95280700713493c8a3a9528070071349889e2a516807e2693473c752a500388e269278ea54aa100218e2692e33c752a500658e2692793b752a5007b80000389a4b43a9528060071349889e3a90048700713493c75200c648700003493c54a00700060071349639e3a952807e269278ea54a0090218e269278ea54a00a8218e269278ea702a5006e8e2692e33c752a50038800713493c752a5165470071349649e3a900487e269278ea54aa100658e2692792790ba952808e2692793b93ba95280800713493c7536d52807e269278ea54a00ca488e269278ea54a2d007f80071348ea54a00f621700713493c752a546547e269278ea73aa500638e269347719e3a952808e269278ea54a00ca548e269278ea54aa1003880000388ea54a0042056
  | 7, 2 => 0x69278ea54a00dc007e2693117e9e3a952808e26927927752a5005480000389a454a0070216e269278ea54a0070218e26927915752a5007f80000389a4aaba95280600713493c7528d004870071349709e3a9528070071371a49e3a95280700713493c8f3a9528070000389a4c33a95280600713493c92ba952807e2693473c752a50021800693113c752a50000700713493c752a5002a70000389a4b23a9526e6e26927915752a5002a80069278ea54a00c600700713493c7520090407e269278ea702a51680800713493c8aba95280700713493c75200dc48700713493c752a500327007134988b8ba952807e2692c93c7539152808e2693113c752a5000a800713493c752a5006d700692c93c752a500007e2693473c752a5006580071348ea54a00421b7e269278ea702a546808
  | 7, 3 => 0xe26927939752a5004880069278ea54a2d0000700713493c753a1525470069311849e3a952807e26927939752a50054800713493c752a4fe547007134988752a500217e269278ea70aa5508080071348ea54a00c6217e2692e33c93ba9528080071349889e455528070069278ea54a8d00007e269278ea54a00f648800713493c9daa50038700713493c752a536807e269278ea7031952808e269278ea70aa5004880071278ea54a0090057e269278ea54a00f6548e269278ea70aa500548007134964752a50021700713493c752a5007970071278ea54a00a8057e26927927752a55080800713493c752a540807e269278ea54a00ca2180000389a49e3a95254600713493c8aba95254700713493c7522d00487006927927923a952807e26927927752a5004880071349859e3a952807
  | 7, 4 => 0xe269278ea73aa5007f80000389a49e3a90048600713493c8aba9004870071348ea54a8d00217e269278ea54a00f6388e269278ea74381528080071278ea54a0070057e2692793893ba952808e269278ea702a5007f8e26927915833a95280800713493c752a50031700713493c54a0070377e2693473c75385528080000349619e3a952806e269278ea54a0090478e269278fc752a50054800003893c7536152806e269278ea54aa12a808e2692793b752a500638e269278f6752a50048800713496f9e3a9528070071349a19e3a952807e269278ea54a5500488e2692e33c752a5007b800713493c7538152807e26927939752a550808e2692ab3c752a5006380071379a49e3a952807e269279157538152808e269278ea54a5500548e2693473c93ba95280800712e33c752a500057
  | 7, 5 => 0x71349719e2a500387e2692c93c752a5004880000389a49e3a8a8486e269278ea54a5500658e2692793b752a516808e2692c93c752a500548006927915752a500007e269278ea59aa50054800713493c753a100487e269278ea54a00f621800713493c54aa100387e26927939752a50065800713493c75200fe4870071278ea54a0042057e269278ea54a550038800713493c752a5000a700713493c752a500247e26927905752a50063800713493c54a0090387e2692e33c752a50075800713493c54a00a838700713493c7520090467e26927939752a500388e269278ea54a00f66580071348ea54a2d00217e26927927752a500218e2693473c752a52a808e269278ea54a00a85280071278ea54a00ca05700713494a9e3a952807007135f3c752a50063700713493c7538152547
  | 7, 6 => 0x349849e3a952806007137fa49e3a952807007127927752a5000570000389a4752a500216e269278ea54aa1006e8007134915752a50021700713493c752a4a84c7e269278ea54a00c65e8e269278ea54a0090408e269335889e3a952808e269347649e3a952808e269311719e3a952808e269278ea54a00dc48800713493c7538100487e2692e33c752a500638e269278ea54a00dc548e2692fb649e3a95280800003493c752a4a8006e269335649e3a952808e2692e3649e3a952808e2693113c752a5508080071349a39e2a500387e269278ea54aa1006380071349689e3a952807e2693113c752a5004880071278ea7036152807e269278ea54a00c6488e2693113c752a50054800713493c752a5004c7e2692c93c752a550808e269278ea54a00c65480071349599e3a952807
  | 7, 7 => 0xe269278ea54a00ca6380069278ea73aa500007e26927927752a52a808e2693473c752a5006e80071348ea742a500217e269278ea54a2d0048800713494a9e3a90048700713493c752a514807e269278ea70aa5007b8e269278ea54a00c65d8e2692793b8aba952808e269278ea54a2d00548e269278ea54aa1468080069278ea702a500007e2692c93c752a5006580071278ea70aa50005700713493c54a0070217e269278ea54a00c63880071349559e3a952807e269278ea54a8d004880071349719e3a9c080700713493c753795280700713493c863a9528070000389a49e3a97ca96e269278ea54a8d005480000389a49e3a9c0636e269347889e3a952808e2692c93c752a5003880071349869e3a952807e26927927752a5007b8e2692c93c752a500148e2693473c752a500638
  | 7, 8 => 0xe2692793b7539d528080000389a4752009021600003493c923a9528060000389a49e4555265600713493c752a500487e2692c93c93ba95280800713493c54a00f6387e26927915752a500488e2692793b753815280800713493c752a500547e26927915752a500548e269278ea703715280800713493c752a50039700713493c93aa500387007134988752a5006e700713493c752a5000f70071348ea702a50021700713493c82ba952807e2693473c752a516808007134964752a5006e700713493c933a952807e269278ea702d55280800713493c9dba952547e269278ea54a00dc65800003493c7520090006e2692e33c752a516808e269278ea54a55007b8e269278ea54a00c6218e269278ea54a00dc388e269278ea54a00a84d80000389a4752a4a8216e269278ea54aa116808
  | 7, 9 => 0xe269278ea702a500398e269278ea54a55006380071349719dba95280700713493c752a500147e2692e33c753a1528080000389a49e3a9a0806e2693473c8aba952808e26927927752a5006e800713493c752a4a8487e2693113c752a5007b80000389a4c43855280600713493c752290048700713493c9dba900487e269278ea54a00f663800713497d9e3a952807e269278ea70aa500638e269278ea742a50048800713499a9e3a9528070071349719e3a95280700713493c54a5500387e2693353c8aba952808e269278ea742a50054800713493c752a4a84f700713493c82aa500637e2692e33c8aba952808e2692c93c752a5007b800713493c752a4a853700713493c843a952807e2693113c93ba952808e269278ea54a2d00218e26927927752a5006380071369a49e3a952807
  | 7, 10 => 0x71348ea54a0042207e269278ea742a500218e2693473c7538152808e2692953c752a5004880071349889e2a50038700713493c54a00c638700713493c75200a8487e2692fb3c753815280800713493c752a4ca5470000389a49e43152806e269343719e3a952808e2692e33c7538152808e2692e36e9e3a9528080071349649e2a50038700713493c753815263700713494e9e3a95254700713493c752a4a8387e26927915752a5002180000389a49e49d168060000389a49e2d5528060071349a39e3a952547e269278ea702a50048800713493c7520090417e269278ea702a50054800713493c9c3a952807e269279388aba95280800713493c752a528807e26927915752a5288080071349719e3a95254700713493c752a5005d7e269278ea54a00c65f800713494e9e3a952807
  | 7, 11 => 0x71348ea54a00a82170071278ea54a00fe05700713493c93ba95254700713493c7532d5280700713493c75200ca48700713493c752f952807e269278ea54a00dc63800713493c8d3a95280700713493c752009038700713493c75381006370000389a49e41552806e269278ea702a500218e2692e33c7539552808e269278ea54a00a84c800713493c702d55280700713493c93ba9528070071349a39e3a900487e269279278aba952808e26927938753815280800713493c7520090437e269278ea702a500658e2693113c752a500638e26927927752a5006d80000389a4b8ba92a80600713493c752a5001a70071349719e3a90048700713493c54a00dc387e269311649e3a952808e269278ea702a500388e2692c93c752a50063800713493c752a4a8217e269278ea54a5516808
  | 7, 12 => 0x713493c7530d528070071348ea54a00702170000389a49e2a50038600713493c7e3a95254700713493c8aaa50038700713493c54a0070327e269278ea70b815280800713493c75341528070071349a3752a50021700713493c54a007034700713493c8aba9c0a9700713493c752a52a547e269278ea54a2d006e8e2693433c93ba952808e269278ea742a52a808e269279277538152808e269278ea54a2900488007134971752a50021700713493c752a50075700713493c7e3a95280700713493c752a5001b700713493c89ba95280700713493c7538552547e269278ea54a2d006380000389a4753195280600713495f9e3a95280700713493c7b3a95280700713493c75200902170071348ea54a0090217e269278ea54a00fe7b8e26927915752a52a808e2692c93c752a516808
  | 7, 13 => 0x71349889e3a952547e2692c93c752a53680800713493c752a4c654700713493c7b3a90048700713493c752a5004070000278ea54a000a00600713493c7525500487e26927915752a5006e80071349649e3a952547007134955752a50063700713493c752cd52547e2692e33c752a5000f8e269279278bba952808e269278ea54a00a84880000389a49e2a4a83860071349889e3a952807e269278ea54a00a84f8e26927927752a500248e2693113c8aba95280800713493c752a50063700713493c7538500487e26927915752a5006380071348ea7031952807e269278ea702a52a8080071349649e3a95280700713493c93aa516807e2692c93c8aba9528080071348ea54a00ca21700713493c752cd52807e269278ea54a009041800713493c93ba90048700713493c8aaa500657
  | 7, 14 => 0xe2693113c752a500798e2692e33c752a50048800713493c702a500387e2693113c752a540808e2692e33c752a500548
  | 8, 0 => 0x1c4d24f1d4a9401b9f89a4c44f1d4a9403f13493c752a500637e2692c93c752a500e00e269278a9400e1b89a49e3a95295403f13493c7538552807e26927927752a500fc4d24f1d4a940085f89a49e3a9528032bf13493c752a500387e2693473c752a500fc4d25c678ea54a01f89a49e3a95280243f13493c752a500547e2692793b752a500e00e2691d4a940085801a49e3a9528000300389a49e3a900486e269278ea702a500e00e269278ea54951b89a49e3a9d0a9403f13493c752a5007f700713493c752a500dc4d24f22aea54a01f89a49e3a9528b403f13493c752a546807
  | 9, 0 => 0x389a49e3a952806
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x69074237
  | 3, 0 => 0xda602e27be7d11cf8381e6076a08c3a5469340293f5101d92ecf9c31
  | 4, 0 => 0x794d3e6a78b34c26788440c277a173a3738c05337040f0296f681f7c6e3a204a6d0a411b6b79b42f6b6c542d6ad481c868f072b16713ca055f6170165ec6f5835d9e4fd35d4e82bd5a507b5b5a146169583cb94155c251b1516b8d644cf2faed4bfd0a69493b71a848d57a4c46fece7943742e4443168200413d64713f1033043cc665653c7195453aa3f020373295e4367f716935a43b94339676de333c0e0730b99be22d4c8be62d1a0e942aab39f929931cb82945264c28c4db0f2891ac83262f281825f2175d1dc7e0f51cbdbd7e177870d914cc46f81215423f10ea98520b06ffb009fba7a908b844f3074a09210540640c029f348f024dddcd007867cb
  | 4, 1 => 0xfb902483f910db40f8efdb26f8bbdf42f176babfed76f36ce82c6cb8def3faafde9142a4d58a3c73d1515a1dcd41f3f0c01d5cc9bfc0c0e6bea57e99b86a706eb4e66b79b4412943b2ba5b2baceb6dd7a6db4da5a44a237da21a9de89845f4dd94e93000943fac7a8e4c7d038cbc56658a7a65328a03a4d6889cfdec86c6521984e4e16f83e5966181ecbfbe8024265b7e7380be7a611fd2
  | 5, 0 => 0x14fc20f514e8ec861492fa871322171c130f4cc413047da312dabcdc126295c211d8402f111017b810224a2c100df9ea0ff0ba6e0fd6c6490fa945f30f4abf780f0cc81a0ea061c10e93c3e10d94ae400d361c470d03324f0cd950130c4d3c7f0c21d1fd0c15cb920c104b690bc633580b891e830b8903a50b8599ee0ac4f3810a7aa1cf09fd841009cafbae09afac8b097a55480977c05508cb3533082dbdcf08121edf07c8463a0760bb3f05d930ee0569bbea054331d60541eb5704ae72fa04551ecc042d87ae040ef32f03e1ca9103696da202b1e7b10278a63301dc0b7c019f6ade0194643d016307430118ec0e00e6c30100cc70d600c368df00670db9
  | 5, 1 => 0x2c2059fb2c1e0de92b6585192b1ea6d92aec1d5729f9e53f29a71b7d2966eacf28a2c32328a02e30284c892c280e7eb3272fff4d272a47a02685493626597a9c262209af25b55bf424ba6907246f036d23d739cb23891dcd2366315923213dac2273880b21bf6ec220e489dc20098f7f1f6968271f4e8fef1f3851a31f35bcb01eec4a681ecd726b1ea55d721e91c3c41e54389a1de1b7ec1d9b74a11d6500581d3eb6881d0f21911cec34f11cd65ce91c053e8f1bf99f7f1b84ab6f1b72237b1b680ab51b19822b1aeedc071aeb9b8d1a937b2f19c44fcf197f79f6197df91d193806be18e428c9189ad9e01809dc0417ce69a0173458bc16fb638f15ba63bc
  | 5, 2 => 0x4574199145109c65441ca26c4415ff2643e2d6e2437f18964371bcf94324e51742a0a3a4418d26734158c6e04114717340b8131e409d9ffa407f442e402a709d400ae5183ffc3c9a3f1033043f0ef7e03f0ce3883ee4dcde3ee247eb3e4993ce3e479d093e0d11c83cd0137d3cccbb2b3b7d06413b4840f43b218a803ab997c83ab5a9aa3a7865623a6c15c6398c88493973b7f138c894c538b8554237c949b737bee7ad373515cc3727602e3637498035eb8549355febc9339fa66e338a373a32ac673432691b9d322a757c31e273b131a174f43180a16f3143cc2230b2ee70307c32612f2642842f1e59682e6629822e4c49a32d6db6a52d4b17d32d1fd8a2
  | 5, 3 => 0x5b15f1b95acf7a0c5a76fa485a6623035a29a6735a274c9f5a24f09d59acccfc599ccf9259389fe858adf46857b10e1a57900e0056a56598568a583a5664333256114ccf55d03976559c45305557f72d55576392552e28da54ccf43b53c89995531c8db152b600d15276d3ce5260ff6b50ae24c3503af2a4501734af500dd5144f53b9ab4f0f22ba4e8f04bd4e80dae54dbf7af94d42d8664ce994834b886e0a4b397a754aefe4b44a7263f64a5e92334a4d8e7b4a46eaf349f0223549e4b664498b360149476255492a978548d57a4c48ca44964878fd9248386b04478e69b14751a0f2474fe6de47135887468d9033466f67c7465b74294623a1c045cb910f
  | 5, 4 => 0x7395b34b736c79d27256f7c0723530a87206e94e7200999771dc999c71733f9471563c707149ba7f712fc59c71121a6570f7f2e670cafd1170a9e0d3708e37a570804bed70785c9b7059e31d704d61f5702d16237016c0086fe1fb206f7514d06ed3043d6e5d24786e47a6a56d9d37ab6d9cbac06d944bc56d7f07546d083cd96c3be5806b9025cc6aa79f7d6a69ac536a1f23e869d41737694bea1a689d220e685a0ea267bd167667847337678075c3674f168366f796866641085565f312b96560c11b629a2ad462913fdd61e8e38a61286a6160ddeb6b60b41358608b4fcd601182ed5f8057ae5f0724015e9251975e16343a5d45ff075c00027e5b1a372d
  | 5, 5 => 0x91bca6f5914b92f4909547799032bd6090098bb28fa116388f4ab02c8f2cfc3f8d1453b98ced6c9a8c69149c8c4d57048bee03fb8b7e862e8aa373d88a22502f89bc2e1688a6ac04889cfdec887527cc87bbddf687b9331386d0003186542596851f5d91845ebb8f83b572ba83ad19678395dedd83586072829c0cd482880fbc81f5086a81b3c25d817ac5d6810d552b80af2ffe8052e7cd7e7742407e6849057e45be087df3ebcb7dc48b7e7d5fb2267d1892f87c3022f07c0d2d927bcc8b1c7b75ef667acba4c67a6b823978e7b12278dc448f78634056783f1d6b7826ceef76f0f9217602fdac755d404c755532a675473820751b872474797f76739b9716
  | 5, 6 => 0xb3a1132cb3616455b33db1d7b261fcd2b2391a0fb1cb0a8baf8654dcaf7e643baf3d31d5af1681c7aec602bcae73da11ae4667f5ade5ba99ad957740acaf1505ac75dfcfabbbf75aaaf044ceaa4a3d67aa18b92fa9918864a984d446a9046bfda8c33997a873e10ba8308ecda820b439a7cdb8e4a766129da6cb7841a6bbec9fa6b8351aa50b7988a47edba1a47a57b5a4415077a41e3505a37749aea32bce65a30bc789a29d0b48a1b98730a1845cd9a0e92f4ea04cfcf99f934a339e8b685f9dd1a3909ccf775d9c753eda9c3f6d079bd2f2f49b4632409b3707ef9b12f18f9af380829a8e38009a58079899bbc0a3968bbe8f9519083793fa8923936dfc85
  | 5, 7 => 0xd89678b8d790c344d6d3039fd6cb8d96d5be5055d53bc995d3bd8ad8d2f2c1b7d2c99d3ed2b4a069d2981906d1681e01d0bbcb4fd063c66acf575704cf070082cecc045fceaacdc6ce65be97cdf485c7cd695197ccb4f03acc14daa4cb818f04cacfd287c9fa4713c8d17566c89c1919c7de369dc7c43825c7ac107dc7871123c77a8d89c5ce187fc59c9447c58ce619c55b61e1c556c60fc544ce36c4a99b0ec47ccd2ec42910eec36f52edc3362f93c208f197c1ee4482c1e32257c1c77251c0a55b7cbf15ffe9bec49987be6b06c2bd0ba0e3bc51a15fbc3ca880bb8dd1edba8de363b85b1982b7a5de55b6f170e8b63530a4b5ece5b1b5723e6cb45c1b21
  | 5, 8 => 0xffc64d4ffd922b4dfd784948fd352c92fcc07f1efc084953fb12e6b3fa88dde7f9735bd5f8440f9df53169a0f4c2d522f406f67af40328b2f37ced06f362c189f1a8a749f165e92af0557428f04d6e2beff145f3ef8eac13eced9dfaec2dc8e9e8e9b104e706a478e62bf6fae607596ae5fd32afe5bbdf7ce4eb8cf4e4d2fd28e4aba201e45784d1e2b02a41e275abe9e1d16363e0b573c0e057c77cdf336ce4df015207de7ea9edde23126cdded0762dddd8c93dc68e95cdc340ebedc31e0c8db9d37dedb447b6fdb25e6f0db0394c6da1d4f6ed9bd7612d9b5b172d92ed995
  | 6, 0 => 0x9e48a0909dd793309d91f1f098d62fc098643e8097deb3a0970fa89095644d3090e0a2a08b614de08b4ea58081ccfcd080eb45b07bde3a207a49ed70767933c0715fadc071413e50711a6b806c686b306b750ae0684b7960606ae9905f20876057f6392056e9a1f0569bbea0540773c051fa39c051c91ff051229eb050439c704bbff5304b5f4f904638e37040ef32f0403f7b80400ce1203c5a1c1039af47103875480036e6d9c031197910305c9480303f2fc030155c302974ac4027f0daa027ebda102747cb1025f198c02523f5701a8cd5c015a4787012c390d00aa68b000a3ce8700a0d3e1009f28700098f7a7009040e500670db9002293310012de5e
  | 6, 1 => 0x14e44e7314d7fbfb14bfa40412fc33a912656573123ccce41233722512335f3412109002120c78151208bcd511f23fbf11e6b19711af26191157d6411134b45610e7c5c510bf3a4910805b3e10711d181068b3b81042542f103f28d81035a372100df9ea0ff3ff590fdd1bcc0f8fce6a0f88e3990f807eda0f7de9e70f0cc81a0f0192640efdea830efdcbea0eb824740e5b3e6a0e3d63840e38be640e1e97150de672eb0de12cdf0dc5b77f0daf01fe0d94ae400d8b690d0d7a5c800d04f8f20cdae9710c4e256a0c3e5ece0c2cb3060bfb52be0bf9c6b30bc53b7b0bbce0d80b8f0f920b4c967a0ac21ecd0abfaaa90a7672460a2732130a1bfaf609fef8e8
  | 6, 2 => 0x21406c1521097a6320f5f10120bd87d820a06d17205f3ab1205a54d82057e593203c64b91fec46c51fe0c6141fd71eb71fd41d601f3bac2b1f0b81bd1ee8052a1ecd726b1ec408cb1e91c3c41e5929581de1452f1ddd8bb11dd924751dd7fef51d89277f1d3eb6881d0c40fa1cc57f401c5ef0191c2cb19b1c0787441b172f891b10276c1b0505101af574f11aeb9b8d1ad6ac1b1ac3d2aa1aa53e2b1a8a9c721a00f04319e0a36e19bd549419ad0029195d108518f99c7d18a6b0e3186239a61835b5da1809dc04180729b617ddf57b177bed51177a34d7174cb794173d46c7172a2cc316ff637d16314d6e162e11db15dd6b7515dad68215a4951d1500d66a
  | 6, 3 => 0x2eab6ddd2ea1186d2e9dd0692e4d2dd82e21bdc82df789de2dcd13f12d8344cd2d3fbfb42d2d81be2d27a79b2d127a812c65d0ff2c366b552c1884f82c0a23652bfeecf92b80d1bd2b66cca92b1e11d02b01c4ff2ac092992a66922f2a47a8ba29d7c05929cdb514297d225e295019f8293d4080293c50cd291fa0a728b49e82289968642896552928016771277b042927796e252741fadc273075bb26e6a46c26e6517d26b4a933269dec712661b9ef265f708d25ff3fbe25e2902325aa263e2551e55624eccf7a249ef027249bd488246e4b592467c8cc23772048236a0b02230430f022ec5ad222991f14221c5ceb21f1e2f521e728e021ad4e2d2143e14d
  | 6, 4 => 0x39a3c7a03980b283397b269c396dc6893967adcd38f2ddea38f048f738e4951e38529a4e37fd49be3781084d37771cb8374e94263706635636f963ec369253953691a5ca368e1ac73684afc33644091a362867d7360f0a20360aad3435936e8f35645409354f3f1c34ad3456348fa406346d2145345ca85e344ed1f7344dd87634406b6c3424223b341e399433d2c02c33cd50e0338c72bf338a42fa338655c33376f7f6336ca7e532e8052732d7a7f032677e5c32453c2c323c06093225839c31fb5c1931fac9fb31e87a8531e5e5923180a16f315eb19a3148ef3a311d7f3430a993b13079448f3069c57f303a4ff82fe367d72f096ec32f062e492ef67cca
  | 6, 5 => 0x47147ad4470d4ffd46e67dcc46acec98464ba67646365df34622676345ee0435452916504515217245109c6544a7490e448dc0d8447f00074456d7964444da2243ec579f43deea714359fd7243583c5f4342d808428d4f7942504c5842447b6042302f5d41a8e6644158c6e0410f96bb40b540d740acc8014066c3c94021e4523fde600f3fcf99563f811ae03f2ceb443f249f883f168ea33f046a3f3ee6096d3edb821f3ed902373eb485353e1477fb3de7f1a13ddb446d3d888ddc3d6570ef3d64f2333d5fb7d23d286b383cfeec0f3ce4d3aa3cbd55df3cbac0ec3c9bcfcb3c6fb2e83c34aed53c107c633b5d14863b40eaac3b1ac4b43ad6a09c3a1f68c9
  | 6, 6 => 0x529349015284a4d25276c89052622fc5523eaf585223280951eb956751aca08e5125ae9551038d0050e74de750c3cc6b50abc514507f8edf507be69f5055883b4fd7c18e4fd4d3264fc780c44fbc72aa4f67a6b94f36d9684f189c9e4f0e1e124ecec3bf4ecdcdf14eccebac4eb60b254e3aa99a4df080e14d963c5d4d69c0aa4d5fdc714d487d114d288e444cf0c8894cc27a8d4c8b73644c6c95844c5a61784bf164114bca173e4babaf9f4b80a0524ae07b2c4a962d8d4a7263f64a51dc3c4a3be3834a01ee6149dc270349aec1a049482c7b494684494925f754491fc208488c97c24859ead648553b0e483aff984826e57d47efe83747eef0554727fd12
  | 6, 7 => 0x618c9c7a6156a8d660d070e760c5f55560b693406046bdd46044f26b5fde5a885fa5cfc35f7944805f038ddb5ea46fb15e99fef55e930a4b5e6378455e4d0d635e050a505df895bc5df84d705d7230bf5cdc1c075c666e4c5bea99115bdec7eb5b6a799a5b65e4f45b26d8d95a346be45a31d6f15a2e9eb55a24f09d59fd1a7d59c81d2c59afd43c597a59985924b5e4587a66b45870fef9583e9c0457fd699e57ead35957e241b457a9d4f95751b076571b05b856f5bf46564675f15640d98055f4f84d55f2635a55b4a99c5581938d5564cfad555763925547de66552702d154e29be35474240f543365265432f1a953d2a05253c899955390f30b5373ebea
  | 6, 8 => 0x6cf33a6d6cd2425d6ca6628b6c3c53e36c39bef06c327be06c1959bf6bedae8e6bdfe2366bca59026b9160736b6ecfa56b5f0bfb6b4b02756b42c7566b2958e26ae63c596a685c4b6a3990926a1f23e86a15c92969ae977c699346f468e6fd3e6891b0786862b2426813b140680775c867ed80f867eca77b67b77ae167a501b1673b9bda66d466b466cb9ae3667f4739665d38b06657fd056633ac4765fa1cfb65d47f3b657bc12e6576d2f7657414516553d23e64eda2ce64e7114f64b9fb56643b481c642a689c640dba7f63eaa1b663e80cc363cfb6e963c38348639db56862e564b962ac10b6628f680962454f236209a07c61a946bf61a5a095619fbb26
  | 6, 9 => 0x7c5ee7567c5447467c0e2c0e7bca77067bb62e0c7b79a9a97b75ef667b3db3697b2ebc817aceb1d67ac7c3007998b2237974b5c47948094078c0948978bcc3df78a5767778222ba17801e28e77f8275177a5154b77842f7977768c8c770aaf8f76b4bd9076a7cde97603764675f88e7975c8daad75b5b20975747fa3751959bc74b3c11674a4b512748f271e743fdb4074199d3b73efc66473d30845739d1e0d734179e172e75c1472e662d3726fbf5b7256f7c071bed06571763e7271350c0c70fe84c470d31e6670ce69b37044ff2c7038f31d702c67b06ff8a4196f45c6056f34c9e96eb4280e6e576a0e6e43de5e6dc75fb86d843f9e6d680c466d4591cc
  | 6, 10 => 0x90bdd9e190a839798fec5ffe8fe3fefc8e6864ea8e4441b08dc49b318daea01b8d79cb198c257d548c1ba8488be59fef8bc6b4328b54bdd28b2271da8b1f5b018a2bfe4789d1c7a689742a4789495ae58922157688a6ac048888791d8886289387de031387d68c5987c6109887c52eeb8797b1ae8751538d86d25e3b862e32a1860e3ae1860caed686052c3185a03fc88556c4c2851e43348508982784da11c8845ebb8f839bce47838a266383580643832595e38250deef81e70fbf81858ed2810c8a9980b50a5580ab6a5b809dc808802c7f017faee2ff7f94042d7f6be7db7f2ab5757f1a3a367f1690157e99ad087e9267507e4786397dc198467da76871
  | 6, 11 => 0xa260be49a25dc203a24f4408a22a7d87a17dfb94a17c1e64a1288515a118210ea115118aa0bdf78aa099afffa0812f0aa07b721b9fa74fc19f64a07d9f5aac099f46fc539f250cc89e3ce2eb9e29baff9e138c5b9e0dd0f89de209679dc6b4799db38ce99d98a7ff9d8ec61c9cc556429c2f5d4d9c1a6f0a9be6c60b9b2f030e9b18f1829afed4ec997f444e992d9dc498d4299e98cf404a98b858d4984d0a9a97e08be396f7241096ecc73d96deb8c096d867639604bfdf959564c195782406953b1220953afb2a951e408a94ca9c459488d35d942bd39593f3c35793f09643933b124492a9ab04925527c29240ac709220120091d6e52e913325b490e5f047
  | 6, 12 => 0xb4864830b44a5c02b4425b7fb409299cb3d188b6b337ba55b331eb1fb31f02ccb3150a86b2f25657b23d6671b18d62ceb1559ba1b134d4e3b0fe4b36b01f52d1afb2b93eafa9b462af29ab3cae48da03adf3ec85ade03903adc075cbad9fcc69ad8cda1fad6758beac8b8777ac770a7bac69f1aeabd8b51fabd518a8abbbf75aabba6d9bab87e466ab813f94aad67499aad4676faa43779ba96c9709a909a9f1a8f39de6a89060b4a7db7596a78f09c8a78b6d56a73ad252a6c65c04a69abe27a67cbf97a64f5f08a5eff970a5c10a48a55345bea4fb7fcaa4d37abca4cd3a75a4be5752a4692934a44c8a9aa4076eb8a3b0cf3fa3831efca2c43c22a2692e96
  | 6, 13 => 0xc9a76856c96eb710c8cc9fdcc85c08cec83217ccc8049833c7401d1cc6ac31eec69e5b87c64ac7d3c624d903c605ea52c58ce619c54c2583c4d56e02c3d834cfc32d7018c3238507c3131dedc311ca75c2ed2864c2e0463dc2ca5b10c2b9a5f2c27d9044c21e993fc214872bc2032b6ac1dd66d9c1db4224c139273ac0f47c5cc0e9606abf844419beda629fbe44dd0fbde7a040bddebe0cbdda3c8ebd3bfa36bd271149bce85532bcbb3a83bc896faabc16c8f3bba799a8bb79bf46baa8d6d4b9d7bb9fb9b43ad4b99958adb9933f65b95c21a3b90655ddb87555f3b86c79b6b809fb38b74980f7b6ee0b63b66eea0eb5ced478b598e26cb516b71cb4ce032a
  | 6, 14 => 0xde6d8e22dddd9895ddcd7b01dd37c74ddd0c5942dc68e95cdc31f5b2dbf06928dbaf248ddba1d834db4c8f51daef44f1da766f0dda35d736da0414dcd9feed36d979142cd921cb58d897bdc8d8848f7ed7f56e2fd7984ab4d6c405c1d6b33a53d6a232ded64c8e46d62187bcd60d2a2ed5f579dbd5eabcedd553f440d50c05aad46e70d5d43ea58cd3ca0fa9d394cfd8d3898084d37e13f1d37c510ed358eec3d2c07d8ed23ceebad2312ef2d2252426d1c2e434d0424319d01c7203cfc8edbdcf1a1dfecf1518a9ce9737b9ce943075ce8cf6fcce7a6307cdf485c7cc249f2dcc1e88bccb7a7fa4cb1ac0c1cafb4e86cab05241caa97ad7ca8c6c9aca4e995c
  | 6, 15 => 0xf318ba09f2993ca9f298c483f1dac66bf1c6d127f1bc31ecf0fc0afdf0db5d0ff0aab745f0954208f0557428f02c2f80eff145f3efc52491ef8954a5eec6a939edda5884edcd2f19ed8edb11ed823401ed63f9f1ed47cdd8ed46bf4ced31b6f9ed058ce6ec2cf363ec0f6548ea89261fea84d95cea223379ea03f1c5e9779c1be9565c51e8d720c8e8b3e817e8a74c1be8829deee72d8190e722323ce5d31ed3e5956d0ae48e82aee3d2c26fe3aaeec0e379009ce362bcf2e2650a82e2140e3ee1b0153ee193ab3ce1798d26e1101104e0f26bfce094bacbe072ee5ce03f39f7e01bb692dff71c9adfdf452bdfd131b7dfc59862df008af1def31aa7de743187
  | 6, 16 => 0xff8129f8fe139ae5fc4f7766fbd7064cfb81d7f0fb7cfb8ffb642f1ffb63a567faff5739fab67884fa34586cf9859c83f8687030f776033bf70c82cbf6ee1278f6af970df54cc731f53f24fbf4fc8026f4970e2ef437451ff3b758b1f3368fa4f3222586
  | 7, 0 => 0x1ae664d91aa53e2b19ea931519c8ad5818b112a418a174fb17f0928317b1e57817ad359017a5a16216b3346d16af77c61658864415d410b61420f9cf13cc6e111315aa9d12ea8edc1273c0d611ec63dd1135ebfb108ade8a0f44d89a0f1eff980edaaba30e96ca550e49e3010e2503250de75f1e0d6be8b10d117bf70cf26ced0ce43a660bfd29e20bcba88c0bca0ed40b4c967a0b08a5340ac21ecd0a4da3ad0a4417b20a39ffc80a16383f0a08b38609e58f8e089100cb076fc367070b8b6105f830d405d6c4a8057f63920515cc330510e2c3049effb403bca05f03a832ad0379f65f0362b54c029f64bb0247c87101e84d9b016d9bbd00d58af600d487bf
  | 7, 1 => 0x38e9832b38bea99338586a8637771cb837366c4436c6c1c23630cb41359ee432353e5e4c352e092b34406b6c341dfdb833837d2e32f2db7c32e8052732de9b8732d17fed31df1fc631d06647311e690630feeab53079448f302c08df2f29da852f062e492e4a3f0d2e1c11bf2d624cf02d5bc8472c65d0ff2c5c76402bd5d0bd2bcc4b8b2b082d7d2aa95f5929d7c059296f5727295269b7295019f828bb1c6c27f1f26d27a41e762798754a2540c8dd24bc8e0924410ba8230882ae230430f022d621ba224a6c21221615b921e2452b20becc1920a7b9b420696a3f20551e271fd71eb71f8cd82d1ef017c61dd924751dd6a2221d8bfa8a1c3fcf2e1c1e203e
  | 7, 2 => 0x5796061d55eb9d8e5547de66552a297755020d49543886a7533667a75312c5f152c9a3f152aebca35191d777515fb1825137fb2d510a5f3b504f41914fd7c18e4fbc72aa4fab78154ec473324debab574d115c4b4ccc30344c84c99c4bf9ab854be6f2264b87b5b54b20f6124a8116dc4a554e1d49482c7b48bd299f48aae23848a9c9e5488d4b2a47d3865b4746464b471ec39f462ca7c3457a6637452ac91a449afeff42e4a6094251977341e6f0b9413e7adf40dba921405d7b9a3fb498393f9fce3c3f815f653e59796f3e3879373dcd5ab23ce4d3aa3cb3fb203c5510193bf04efc3bb6e7703b8df5893b7feae63b368a2d3b00e4393ac971323ab0b2b1
  | 7, 3 => 0x72a13f7c728dc7d57267a01f724e41e97154cdd070d3a4ff7073f9227044ff2c6fac2bda6fa3e4d76f79cb5d6f208e186f005d696e7efcef6e61cbe56e07ce726defb2a76dc657966d680c466c32f9246bedae8e6bed8ff56bec228d6b7dde5d6a7fe23d6a685c4b698a790c6986e3ff6958bb2b6937222d690b827468980c17685ec6806821c19c6792c4c56718750966aeab3c665eb03a65df49206591f9d7655a21e364907a3e6458988063ef110563e146f7631c1ba362fca410622e301060bedd0f60aabfb25f5e99b25ebd30795deae25f5d316e245cf8756a5bc527de5b1d7e1a5a2e9eb55a2b1125596a67335924b5e458b901d35877fa3e5868c69c
  | 7, 4 => 0xa09d0b5aa0363b049f90da289f250cc89f1313949ecd512a99b85e059994ebf698bfbb1e97f82a0797ae95f89770cbd3975f5cd39705bd1296d867639653bfd1964180a99578240694d6bacd94cf9d1194be5f37948e69c2943f6806942bd395941cf5fe92c6497b91824fb0910ed57c90d123198ffee4748fdeb6248f375d2b8ed12b8b8e4441b08c0e82a18c0bedae8c0527e28b9f428d8b9f1f1f8b4b63138ac260a58a5210fb89984c2c8875fe14860e3ae184781831843e01828358064381a7458281858ed27f409ff17f0c20f67e3c94b97d5d0b597cee23687c57754e7b1bf91d79a537ea798ea70d7956509a777c8d68771c641573d3084573a10944
  | 7, 5 => 0xd0090781cfe6266ace73601dcc248df4cba722e0c7b3dd99c76386dbc6f6dd37c6cc3afac69e5b87c605ea52c5bf37d0c46fd6d9c215485cc1dd66d9c1b8cce1c19def7bc0ff0812bf624b35bf278803bf0a26b2be9fbdfebe3072d3bdf5bf05bdf13c27bc028774bbfce8e8ba604a67ba2f3eccb96ddd72b7eafa93b6decedeb6bdc2dab56cc01eb500f34db3ebd5dab339200bb246b316b17ddda2b16737dcb135e975b06c7e0db05a0ff4af658b46aed669f7ae073f7fade03903add2b44aac5b018faa76a288a78fc8c6a74e9660a72cb610a693f85ba640fa7fa4e0e174a4d37abca419b5eda3b0cf3fa2f70a70a1914e09a17dfb94a12692bfa118210e
  | 7, 6 => 0xfd3467f7fcce7ad3fc41fb02fac09c7ffab67884f9ca245af93c1e68f883d8c9f802876bf776033bf6dcc6b5f6cd428df6196d43f4f5ba5af0db5d0ff079d4bbf0756742f013c108efc00fecef8767c6ef59a335eecda2f7eec6a939ec9f223aeb47f42feb07a57eea8e2f60ea324cbfea223379e9b8d737e8e49988e841eceae8385648e55764d9e420c9d3e37e98fde3670504e3146977e2bca707e2452de2e029195adff4e7ecdf008af1decae4fdde0c1ab5dd3c2208dc4caa88dc479d5adae8a88bda8db153da766f0dd6c405c1d688d8a8d671cb08d4e869cad455e4e3d437d8c0d41123a0d394cfd8d25c33fed1bc1e68d18a83d2d1568cf2d016714c
  | 7, 7 => 0xff919ac7ff7a642cfeaf9a4cfe1e8481fdc74d45
  | 8, 0 => 0xf93d9d98f079d4bbef8767c6eb47f42fe420c9d3d21051c1c82dd68ec1b8cce1ab306757a47b56399fa06e539a7222d494d6bacd8c0527e28a5210fb7033902c6718750953f02c76488d4b2a3bf04efc2e1c11bf2b9dd74a2a0c2e8621617e8320a7b9b4062ffba0018f4fc5
  | 9, 0 => 0x21617e83
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xa57c74cd8a29f6407e5ac44e65ada8b3450d697f44517c6023d739cb09cafbae
  | 5, 0 => 0xe3ebfdc0e34d7ff0e0e8a410db1e9320d5285c30ce5e2a90c86cc790c1418de0bf77bef0b9ed13c0b64321a0b5c48640b1d72ca0ad6a41d0aa0fe370a5b95c809a23fe6097e4cb0096c185c088883f1086f2695081e6afb0799ba2506c7530206a9c7c406a83acc066ed132064dcac50629cea9061e717006133a53059e4fb5058ef5ab0515aeb404f3070204d5b75c04c5a2c504720e87045cabdf0435385203b2bb7f037daefd03542abd02f965e002e808a802c9767002ac1d31029dc67c025b9a16025a1138023f39f5023ed3be021b3da501e71c7e01be2d09014fbaa000c7827100c58a9f009e6b43009a7f9600845839003079c50028e3a900135319
  | 5, 1 => 0x1d05a3fd1cf983411c6cb1301c071c501c05e4a01b6182d21b3520bd1b17d1171a4e645019fb963019e0a36e1990af92193ddbf318f2969718dfab1418d9f11c184e2f6817ad359017a2549b177d33dd175713ac172b80de16f9ffa516e084fe16c76781165c7305161fccfe15d689bd15d57ebc15ad76a414fdd22114fb5137145ea9db1459790313cce95d13c4386d1366172a13655b321343f6f1133f34ad131f2a4212a78a44126d01a11252d35d123ccce411fb9a7e11f2382511a128f11175c65b115c5f1f1137a62d10d9d382101ea49f101be2370ffe2a0a0fe0eb4c0fd365010f3624f40ef6721b0ec0a71f0ebed8eb0e9863390e7251530e4ba448
  | 5, 2 => 0x2f057b962ee95e742e9498332e90ea192e862a202e5e612a2dd4d2672d6d9a992ca203d62c602f302c19019f2bc61f402b9125ad2b5aa1832b36cb902b1a71862ad7481c2a77cf1e29cdb51429692ef8295019f8294b881b2923967d279cb6cb2786a42227796e2526783d03263719ba2540c8dd2538f46224e8177d249bd48823f5b7c5236a1d0a23197ddd22d621ba227db92822486d59222390cd2200bf2c21e3be78217ab7b32167419921617e832125b7192122be8d210f534d20ff75e720ab311420962f84207b59f9201535bb1ff1855c1fe666aa1fae1b561f8ad2b01f3f8f7e1f3bac2b1f00a3281ee89b1a1e7d732d1d85890b1d1bad701d1ad27b
  | 5, 3 => 0x46abd1c04683c087465218214635e617460a6ffc45e7562d45e56e38450bfb9c4506e3f544f93ec444dfcc6144baf37b43964d0f437d7f0543241b254267fcf342504c58411e411c41038bff41030a9540dba92140ac2e973f9fce3c3f9f27393f9aeac03f7d20ad3f6e4a043f64cebd3f10b5a43dc922693dab919e3d53e92e3cf5ea253c00343c3bd514113b8efb9d3b7f8b6d3a9f6a883a8f01153991b354398b1ba2390f2f0b38b2ea2237cbcbb236555abc362b9f2435608baf352676a534e78854348d81fe33c486653318119332a3e39d31f7202c31bad3a0319469c43192b8be316351c930c9001330c4e66b2f3a9c962f2b23112f1848552f05f82b
  | 5, 4 => 0x5eaa7d8d5d3059425c592cbe5c3406265b9a98185b451f2b5b40e0135b2a7a8f5a1c723f59b28d39593dbea158b2a968583ce0ee577fee8857582ca95717c7f956897cf5552fef1e552dc89d5471a6115454e41c53fcbb7053eac31652a62b0b520ba88f51a3ab67519d3bd251727dcf50d615e7506b636c5055883b502a31064ff5efeb4fb0a58c4f8af3994f5791334f49cd114ef1e4804eec875d4ec7972c4ea3a9a84e8d91084e3213974e1388bf4d8ed9544d0468824cb5732d4ca265334c5e3d6d4beee6704bda59ce4bbbff334b9bcc354a5ed2554a3dcad14a2bdfc04922215548c681524800908547f5f1c6473c61f546e4d89046c56bd146c432ca
  | 5, 5 => 0x7388013d7336f0a0729b9f54726e79e4721f1f9a715d02d370b1a3b57070714f7065291b7038f31d6fae36a06f9bc4e76f2123586f1eeb046ef0501e6ee184f86ed068276db3d7946d9277d36d5879a16d0b5bd76cf2d6cb6c9e3e426c2894746c20d6ab6c08b0146bf8c6366b7dde5d6b07174b6a685c4b6a1c8ef569d369b769a7328a695b1f0a68b4f91e689bda836891b078685ec6806778a1f6667a09676631f60166237c2a6606341e657ecdf8657bef79650dfa1864ea176264796771644fbe606447b619643b481c640b8e5663d7394763acf0a663aad5726370d0f56342d84a6248fe51622566b061f812656116ea0760f6be1660d070e75ef9cc49
  | 5, 6 => 0x88ca551c889b089d886c1eb5886a4bda881e1e2b881af03d8807f1f087b4403e875df0c78724e43386b18b7b86a988d58665449d860eb81e84d0767d84c4c329847f2aae842a91ff84159a6b83e806f08384555f83579638834d7592822e0e3d80f32a8080731a958053db4f80335fe37fca979e7fc668a07f8f696e7f6dc5617f4e37087f1690157ed758077e768ab67e4786397e00d4017dd931177d602e7b7d3a882c7c7823d67c4fe8477b91e4c17b3779817aed79107a1a1a88798ec5ee798e58fc7947e1717935201d7882e02f784fafe8781f7e8c77f778e076f75c2576ccf1d2767d15fd75da21cf7595c30474642df1743e2f9673c22e2973a5496c
  | 5, 7 => 0xa0fd3721a0b52c21a05ff7859f9bc4589f7c492a9ecd512a9e54e4899e3456d39e13b2239e058afa9d9a4d6d9d19edfd9cf6a5579bb2efe29b85de709b025cc49ad53ae19a116afa99929532993215ba990a190b99038bc198e99cf098c6d7e297ae95f8972dd97295f55fad95d7ea2595b4c74e95926ced9543b79e94503d7a93ad085c936b63d3936959b9928c691792408b7f91f3083291c6a447917cfbdd9072750e9037eb918f964ef18f771f0e8f15ff3e8e73b1bb8dc4afce8d943f5a8d121f638d048c1f8c91b1128c6dc6238c0e82a18c0bedae8bd5147b8bbbb37e8aec3b3c8ad833878ad093ea8ab209c88a588b408a3541db891652eb88d52085
  | 5, 8 => 0xcfc8edbdcee12303ce81ace4ce5a7d23ce0f522dcd44e839cc71f706ca5f1722c860d5bdc810b412c79ad836c66c4821c605ea52c5dd2a5ac4a241fdc4528725c24c2843c1948859c0d8b523c0ab881fc029b05fbfbffd97be2a20d2bdf5bf05bc63b30fbc425bd8baedf90abac5ee1db9802201b971c86bb86955efb809fb38b7cdfa77b611ecf6b5be62e5b48b4d85b377dec4b30b6183b160a398b06c7e0db0669abcaeb91ae0ae1d1081ae0798f5acc75f82ac377968ac2cd646abbeb2f0ab4e3393aae06068a9dc6f16a829fc07a78fc8c6a78c7477a74e9660a73199d0a6a01221a441ea25a33e0846a3143b5ea2e9cdbda2356693a1f4342da182a524
  | 5, 9 => 0xfe812d5afdf80f5bfd549661fad5c262f5359811f16af63af0e8582fefd7838cefacd638ef9735d0eace16ebeac1638ce9423e5ae8a4e775e7af307de6e2cc13e5b819a7e544447ae4be6f1ce4431ddbe310ef4ce174e00de07ae569dcb22e0adcb0949dd7a30ee8d724c98ad437d8c0d35ffbe6d2eb4994d05658d7
  | 6, 0 => 0x783ba9d076f1056075becf1064bd0f5064af30d062ffba0062abafd061bb267061b08ed05de76d505d4c74105bdfd5605ad2b2105896eca05881746056cdc70055f7880051f26f204f0063904929c4c0466293004594fcd043f0359043e41a20435385203f3a4a903e129d203c402bb03b2bb7f038c1c24035dc9a003246c0202ff18bf02ee27b502d4540d027ce48b023ba1f20236cece022e43d9021a8bfa02167fbf020db153020c61df01d5ff9301ce283501cc408a01a9d429019c7dd1018f4fc50181ed64016d9bbd0163b13f015f82590133fae600f3259800dd7e2000d5996d00cce35c00c84f9700c8245700c28f4700b1f33200a34ddf0072f1c6
  | 6, 1 => 0xf5477c70f5080850f3b241f0f2fcc0f0f2b1e8b0f285a570f0dcee50eecf2370ee7affd0edb04920eb34f2b0e744b6c0e3ad7050e2bd19d0e1b6ebe0e1720800e1582360e0ccf960d8826ed0d6c0b140d24616f0cf26ced0cd281350cb4f5550c45d9440c42e48c0bdb65100bd52cbb0b9f512b0b92b8ab0b91bc3c0b7bd0110b64321a0b4b5d620b3c67130b23d2420b0e0f7a0af2cf1f0ad4fabe0aa499fb0a9988930a5e41e10a5b22100a4d72710a22fb190a0f45fa09ec9eb809cfdadf09ae78910957c0ba094426330920f4d108fd412a0898c538084c5ae208344896082865d50824c54008224f7e07d5c14807c5503007b2b2ce0799ba250784a485
  | 6, 2 => 0x177614a1176cd57717591bd71728560917228448171e6d4c1714fc2916fd1d8416f9ffa516f370c116ea30ef16e8ff1816b38b8116af77c616a3e60c1698b3db163fb4f0161a60211603b0da159395e1158331c9155897341555acde154321c915395d961525d22315244ba014b8fdff143d5fd113efefa413dc55f613c4386d13b5573613a2d48a139d1a5c13718b6413645b001349010c131f2a42130e31fc12e528d512c4100c12bf98db12b0930c124d6e23124a366812428d7412317eee1215fb8811872ee511249b49111882af10ed2a9c10dc08e610d9d3821088dd791066929e106317b110339e67101464650fcc8c530fca91440fbfcc260fa29be4
  | 6, 3 => 0x208cebd2207b59f920653dba20551e27200526901fd477e81fd340941fcd9f7e1f8bedfd1f8ba43c1f8ad2b01f6947241f5979b01f492cfe1f2d7f051ed10de11e174ac61e0fbb291ddd67271dd682361dd1159b1dca3eba1dbcaf0a1d9a5ad71d7bbf871d76d9211d359c9c1d2e80781d2184181cf98ddb1cdc6c4e1c5015671c3968fa1c25dc361c25ca231bf486b71be995b41be40bc91ba377131b61a1181b4d57811b4901911af1cc801aee8eba1a5efafb1a52971f1a25231b19f1113219c8ad58190d99be18f04a1818eed64f18e3d68418b7c8361894cdc51873fe0d186240bc18553b8c1854e480184fcb0e17bb1b3417ad359017a25bdd177b436d
  | 6, 4 => 0x2b00c22a2afc80042af73dbe2ac0c6c22a686e162a1b738c2a13d54f2a0c2e8629f41f1229dd2b9b29c72b7728ec098028c1af8c28bfcab0289c39fe2886d28628640c632858cb59281da12027cd2f2327c100132798754a277b9ba5273d4fba2710e1cc2704c1e026437517261b89fa25def12f25a0638d258d863025629b96252f0bf224f7b92124dac38a24d7ac4124ba04e824b1cc53248e95012487040e23f168d923e1ba572343976e23321c34232c83482309ea6922fc1f4622e0415c22d621ba22c3d0432262f30d221595a821e98e5721c48355217095102163986721617e832138983d21265fb1211e744e2112a59f20ee624f20e78b2120a7b9b4
  | 6, 5 => 0x34e0c288349679163465ccb1342de44a342dd3bd340fe26e33e2271633b4fb41337b0cfb3374fa6633617d8b335c4fc2332daba13318119332dadaac32d1fdeb32b56abf32af5e6d32ac11c832a601b232a2f45d327b51f1326d25b9325802c232507e52323014043227ec8631ac333a30f3c6c430b60439303a609e300fe7d32f9e58e72f91b3c22f7d21a42f2e213f2f1848552f006df02ef3ab472ea34c482e3d29ad2e1c11bf2df0a06d2deb78e02dd5946b2dc195532d9b35922d448a0b2d3163f22d0d29532d0c14a82ceb643f2c9a27132c68ae922c633c0c2c602f302c4565ec2bfd7ffa2b9dd74a2b9125ad2b693c042b631c372b61a6bc2b46139a
  | 6, 6 => 0x3d2e71a13d19af543ce7a5503cb85f443c873e943c6af5ad3c687ab73c559ae63c54b29e3c490a1f3c16149e3bf04efc3be649d63be376643bcb94f53bac0df23b612dad3b5c2b453adad65e3aa4b7af3a9634953a727ba23a3ef9023a3cebcf3a3b66e13a3278c23a21ae673a1c97713a19a32939fd8d4639eafaff39e8763739975c003991b3543958e7a73924832438d2e4c338b04cfa38a2ea3a38456b643837e4183828fc133805e45637f2c8c937db5fd337db5a8b37cf8cc737c587e537a60d033759cd123726c32c36ba661f3695ecc936938b453667601d3660618b35d2b0e235d2446d35cb0aab35240558350cb5bf350a9bf734f50bd834edf886
  | 6, 7 => 0x44d4aae244bd5191447db60844716578446fb0ea44349ec843f6505543e6b64443de643c43bfcf2e43bd4e4443b9cf4743afade5439e6ad8434922c1434625854332e8f743269d904312a01e42e98bb342dfff5a42d268c942c96b7642b05bab426bfcd14251977342452c104244ed37422a0c6341ed9f3341e3992841cb8df3417014bc41200e8d40f2d99c40dba92140968faf40760eab403ae595401d95ef3fbf65403fbb5bdc3f9fce3c3f9f7ee23f9e62753f94a8783f6e4a043f5a45283f5266ed3f3fd7a63f2018ad3f1815b13ef2660a3ebe51233e4ac2093e286e0f3e0631073df521243dc8a8593d879d2c3d568bac3d43f4ac3d3b03fb3d312efd
  | 6, 8 => 0x4c88e6754c76becc4c6f6acd4c6b450a4c66b4b84c60be4a4c46b6014c14d1a24c0c79954bf78de74bdc7c5b4bd89d464bb99f6e4bb1ac734bac254e4ba4202c4b7364634b1801e84b1196dd4af303074ad3ab5a4a8007904a5ed2554a41414249e826a849af9694499b61b54987bfa649865924492cae734922ab5a48f8029848f4209948bd299f489eff2e488d4b2a487c08f94878b772486f481c4857f5f1484d2aa0481b7b5447d73d1247caadcd47ad150a47a5e4be47906d02478b922e476335604746519c4705ed3f46d9e7fd46b69f57463f8ff446395d7e45fc35a645e7d3eb45e23dc745e1a14c45bd43c34599a935459469154506e3f544dee79c
  | 6, 9 => 0x5545efe9549f882f5441f0ef542b5cb65428435e540ca58953f02c7653e9c91653334080532e3a785323dc3d52e2c57352aa9e4452a513f152735f7152696bde5262ff0e51f7412151ba1a5151a3ab67519d4f625114304650fa9a8f50f0358c50e33bc850e2bc0e50d615e75076e3bb506b22185051f2b4504c5b7a504900a8503d88954fcf3ca94fbcc2934fb945424fb743794f904c294f7c24684f3202b64f0ed7754eeced0c4edcb5aa4edc0ed24eb5bef54eb17ae14e95ca434e588a334e1aee6b4e0677874de323e04de227dc4db01e064da5ae5e4da0f5764d9a31e54d56f0df4d3723fe4d2d439d4d0ff3f74d03b6784cd36af34cd2c6924c92e698
  | 6, 10 => 0x62ce3ae0629dad05629362d46251b1a3624bf31062346796620f901361e82d8b619c4d6561950ba46185a3d5615c1954611b514b60c46e9660aabfb25fe8babb5f92d7555ed2f29f5eb2b1fd5e8bd4d45e48ef025e3d699b5e06c1945df4f3ff5ddd91eb5ddd90cc5dc4eca75d9cffd35d8d827f5d50d9565c9842355c8a035f5befd7455be9e8ec5bdf32c55bc527de5b87538b5b69dbba5b2443e65af759f15ac5119e5a94edc15a460429593dbea1590b784458d57c9c58ca45de58b2a9685879b6e95868c69c582ac467580647bd57fa88fe5738d61857371c9056f77d9956cdc9a3569203c2566702f356300c7455c21ee555a66281557bd96d554795ab
  | 6, 11 => 0x6c2894746bec228d6bdce2246bd89b206bcf5ca46b7dde5d6b6831b96b2bfd876ae913296ac4198e6a9467876a718fa16a2a7ead69e2f71669e04278695b1f0a693f143969356fed69317f0a691094836906c6c368c4ccc368c2494268b8ce7668b3c6d668a7475c68a5246d68a468c2687f04be685ec680684d7d9c6823a7ae67d5506767840ba16718750966fe866e66ee140866cb140a666e92be65e24fb065dfcc45657a5ace656511dc6541c9366535823e652854a764cda5f86496510664934c476486cfe6644fbe606404c88a6401cced63e50d3263cf993e63aa74846393fdc36370d0f563634c98633381fe6326d48b631b1f08630f6d4662db29bb
  | 6, 12 => 0x75da21cf75ba3724759f1532758e57077562832374b8eabd74a96f0d749cd1ff749c863d747e156474524246743e2f96743c4f957404c0347400c94d73cd54ec73a171fc735d96ee72ec96b072dbe0f772d318ba72d1c95e72a076b672730f377258b1b571c5c942719c5f51714d71237140e324712be4357120bfd071109262710a95cb710976837106cc5470fe362e70de9d9d70dcffbe70c4bdfd7059164c7033902c6f9a5a3c6f94e9fe6f5cc4d56f2225516e85bcab6e802cff6e6149d56e5563686e256e256e1986a16de72d9b6de5a7626d9d31286d8bb2076d60c5c46d41ae0d6d16f5c66d10b4af6ce7caf16cd65b756cb4dac46c7d3c3f6c75d3ed
  | 6, 13 => 0x8212153281bb52a581b79f3981aed20281ad221d8142412c8126f8788125ee9381172cbe80fd5ffc801f85027fd859427fca979e7fba6c157f84d4457f52ae3e7f152dd87f0c20f67efae8317ef53b1e7ee39f4f7eb99ca77e54874d7e0e0b0a7db1b3707d63393c7d5b769e7d3f35687ced9ec87cc83f487cb9d8547c7af6e17c66255d7c4fe8477c4178917c397e8c7bc82a3f7b9e5cae7b1bf91d7b0430cb7ac4db557aa236317a8374457a52f3b97a474d2a7a20e3337a1f040e79b7fdcd79b1bec3790e806478e73ce378b99e1077a00efb778199d077437360772a64d576c5a6ec76bee55a76b526ad76a9703f76a81efe7666ec98765d44f27637b6ce
  | 6, 14 => 0x8cd812078cb6f17c8c9434c48c4f5af58c1d137d8c0e82a18c0bedae8c0527e28b9bd6908b5777db8b4d21418b48923d8a98c71e8a6f3bef8a5210fb8a51c4b58a3c9f2d8a2e7c0f8a2963ad89f383d289e395d3898ef6ad897b2a7b897022778955ed2888ece2e3889eadce889ad0de8887a338887b652888667d7888599e7888489d22883da9c487dc34b187d2b0568784d4ca8747968487327f40872c6a8886fc61df86aac5af86531046861dc56d8601e05e85acc7f885480a068530b640851f68e1851c7a4484faace684f7aec884e6abfe84c7bc7484c4c329843e01828433b9ca840afe5a8341f05f833007ff832ff6bf82ca43a582c45414823cdcfc
  | 6, 15 => 0x9a3be2129a04fb5399db699299d4cfb399b86d8999776d5a996cf9329933a9ee9924f7dc991da50199038bc1989b77019866c65b981bde0c97fbbb5c97ae95f8976c10949767b4bb96f4d1299698d8b4969774b496658a16964b5e0495ec256095bb9db59547ddde951fa8e1951b881f9517f2b89517c0a194f69f1494d6bacd94b932a4944977ae93feb4e593358831932357a093000efa92fcd16292eede4792ece526929660c7928c691791cff1c8917786259139bdea910ed57c90e4ef5790b84a8490af00b690a829fe9078b0989075a0f39065ca998fa7dee98f6992278f5cb9b38f4e10cf8de1ba738dc4afce8da1df408d6bdad08d1da46c8d0e153d
  | 6, 16 => 0xa937c319a92eec2aa8f7c627a8b229c5a8b2073ba8640675a85f2ffba820ffb4a7e6d9eba797b1b3a78fc8c6a7846933a74e9660a710f26aa707803aa6d603f7a694d191a6736c9fa61a7153a4e5d54aa4a78734a47b5639a436fceda3d0ef5da3937501a3526365a3502ef8a33f5706a2a4aa66a1f5831aa159ed67a0eb2934a084c628a07c9be6a041f461a02d7736a01b057d9fddb1bd9fa06e539f969bff9f90da289f20f4069f0dfb279f00c71d9ef2c6439ef029939ecd512a9e1f45489e1e4e6c9ddb7fd39dccad039dc9c2809d923d8b9d165f729cfda3809c9f8c799c16fa3f9b4071fc9accaa609ac70d469aa5e3c79a7222d49a6ee73d9a460c20
  | 6, 17 => 0xbe05a9d9bdf5bf05bdf13c27bcead72dbc75118fbc5e6aaebc206a7bbb5f8f7dbb5ca211bb1d2c59b90d7f47b8fcead5b8e3668eb8cb7a75b8b0728db87aca80b85621e4b80483eeb7f2adf6b76b61cab7589b02b6e21ec6b6d81a88b67361c8b667bdd7b613c6e1b5a75c9db5723589b542e0d8b48b4d85b396dbe6b2c87156b1e12144b1dfa3e0b18aef27b139fb27b0f9c963b06c7e0db0354bc8afca4378af7522e2aef50bafae4cb6c5ae2ed2dfad2ca818ad25ee4facf264dfacea9abaacc741eeac567b13ac13f7d5ac09b156abecac21abbeb2f0abaaf755ab87b3f3ab306757ab2787eeaa940d56aa3bfd06aa0ff269a9b460b3a97d042aa94d748c
  | 6, 18 => 0xd5a487b8d57e650ad4754cb3d437d8c0d3f81fd6d300a97cd2e7c92cd2a96a62d21051c1d2005ee0d1dca21cd1b9d18ed17b3865d13d3e40d10df1ebd1092d0ecfdb669ccf9489d7ceb39769ce9ecec2ce0f522dcdf9f439cdef59c0cda12909ccf94900ccce7e54cc7f4c28cc248df4cab12ab4ca5f1722ca1e026dc96cee36c9695205c87f1c62c8797563c82dd68ec81deb42c7b3dd99c7b2f3c4c7ad1a08c787086ec7390e67c6f6dd37c5a753f8c42cb5ccc3a64965c3886a09c34794d7c31335c7c2dbc489c2d53392c2bd5875c1ff4a7dc1f94f0dc1b8cce1c1abbe8cc0a58f9fc0259eedc0158f87bfb64efcbf13589bbed63e7dbe950c17be798d9b
  | 6, 19 => 0xf8b83da8f8a75a5cf8a33fd3f7c4574ef6237493f5d4fae7f3f760c6f3037b7bf257589ff1ee77f2f1ac28a0f16af63af0b11da7f079d4bbef8767c6ef44736bee97b613ee2ed60bee265982ecc9f989eb47f42feb07a57eea483aa0ea2d0593e9bcce2de9864bace8d8a9eae841eceae8385648e8084e00e7b685c5e7548276e6c58bc8e48447b0e46ee038e45600c8e420c9d3e3e1fa6ce3b9d119e2452de2e1f37221e1535c8be10feb72e0c282cfe09d0d20df9ff10cdf8ed6f7df4d05e0dec667a0de2f9c48dccf98d3dbfafe79dbc68846dac427bdda962453da6c80e0d9bd74b7d86c6d2fd7fe37fdd7eb2c0fd7e4397dd688d8a8d5c604d3d5a7c5ef
  | 6, 20 => 0xfe534cb6fcba9f44fc7bb2adfc77f39dfc21ed86fbacf2f7f93d9d98f8d901d8
  | 7, 0 => 0x12e5740412da964512b0001312a6a89b12334a87118415ad1168a4301084134f106c54670f2719d70f17701a0f0ead360e8d9c1b0e550b770e2bd19d0de4cd140d6318410ca8df620c8c18d00c70ab4c0c2ba1bc0c1e0fb00bb36be90b9bdb200b6c126f0b17369e0b16ead40aa499fb0a79b2480a10ad190898b05f088a56b90848017c083137b5082865d507e3307807c5503007c04a720745dd570707079b06cddd7d06a9c7c4062ffba006007e16057636d1056bdbf404f708c20493c4290457b14503f7bcf303be41c403a8e46202e808a802be6532028e69e6026c869b020db15301c6001801b2c1cc018f4fc5015f8259014f851f010a0d5900d4b33a
  | 7, 1 => 0x23b3094f23193f26230784f322ba4609229543182280090f225d3dbf21f8707521af3faa2191336021617e8321265fb120e2636a20d03fae209ed33920953292202ceb241fae1b561f8fd97a1f8ad2b01f89cf411f0336471ea5a3a11e78934b1e7171951e174ac61ddcc2931dd54cdf1dbcaf0a1d7671571d359c9c1d17eb751cfb57141cf9f2f71c071c501b4e65aa1b1c29b31b0258cd1a85e84a19d707011939e4a7192509c018eb281118d5c57c18acc3bb1894248718735db418553b8c184fcb0e18269a46180c76d117c74847175955b2171a09dc16ffe837163fb4f01626e11e161a602115f8dbed1585f021154e8da2152660af13fcd05213979696
  | 7, 2 => 0x3ef4941e3ebe51233ebb18ef3e4bb6b53e4ac2093de464113d90fd3a3d8426a53d80d7603c67932e3c3f27613bfb10a73bcdc0793ba996fc3ba312d83b612dad3a757c0e3a1a05d839d4350e38a7f43a38a2ea3a380607d137f1a21f37ee2f6b37db2d8737a1273e371ffd6036c40b84362481db35cb0aab356ce6793517fd053448874d332b1feb32e40c0531b5c2bf30a98ec9305da944303a609e2f7d21a42ef8e6d02dfcd46c2dc29db62db549582cde9d762c9a27132b9dd74a2b73ae932b7091a82b4b82b92b3154af2ae4127b2a7742462a0c2e8629a5ce4f299853422921f1db28616c6527a9369e275f05b426c6013425afffdd25a0638d2588243f
  | 7, 3 => 0x511c1dd150fa9a8f504c5b7a4f962bb74efb44a34ebbbb274e6984f84df19bf74c6f6acd4bedd2524b47ae444b125ce84b0555454abb43d14a3b72a94a34d0ca49dd318d48f4209948eac49848871ad0483a5bca48237d21480faf4147d492ad47c024fb47a34060478b922e47567e1d47481d1c46f5720c466cc65e46526a4b45fbcd1745c6c5f645a72916458cf85245858e0b4562877644d2a49744cd8ba644ab510144134e1e43c841a2439e6ad843269d9042feb20642e44d01427a5c8b42452c1041f0782041e3992841bb1616419e8170417107ed415dc59240b3cf734093a4fb407e9af8404c1ab83ff7bcb13ff1904b3f5a45283f4be6643f3ee80c
  | 7, 4 => 0x6d102ffa6cd3a25f6cb2d9e26b5d19136b522dfe6aa0eefd69c05b056900a50d690000f7688524ec6791bbf8674cea10673aa18966ee140865d47e8865768eb0640a2ac16382f112630f6d46630453b562ce3ae061d08b646057c17c5fd4322a5fd3c0e15f9358725f2e06515e2c853d5ddd91eb5ce85d685cac16d55c9adc795c6a85675befd7455bdf3a955af2ac975ac627ff5a181ca159c8e7f358d99282582ac4675814c2a057458f9957272ed2564b3cd555f705b755c21ee555aeb3d555a66281550311a15490a1675444350453f02c76538f08b65336c4b353307960532e3a7852ae618d52a0fa6a51fcbf6251ee8c00519ed09c5174c3e1513e9844
  | 7, 5 => 0x838c013f836f8b588339c0e4830c866c81762f4e81627c5e80ab766b7fcd76b57fc1894a7f152dd87f1344f17e5eeac07d2b273f7cd361327c9b47687c950a7c7c3a8db17b7d2aec7ac4db557aa7e2667a6fe8f37a48bd8f7a0b168679a9860c7960af4a78f104c878dca9cc776cfbe976ba01fa76a9703f7660e1e275e1c2e575c42f187516dd03745c9982741fd1b0741dd33b7404c034739b3774739513f27393ac717348ac0c73347c5f732a39be72ec96b07258b1b571d193e2719eece67106cc5470de9d9d70d96ffc7042e5707033902c701fed406fdd943f6fb1b02f6ee59f386ed08ffd6eb8c48b6e3bb3b66de72d9b6dc335426d4a6a676d1dab07
  | 7, 6 => 0xac825ab6ac1d3084abbbcfadab46f4ebab40b2e1ab306757aadcc891a9ec70d6a9dcc71aa938dea6a86a892ea7e6d9eba770a8eca76947a9a68749fea4ae7b9ba47b5639a3c1916aa34b9d99a2c3d4f9a247a7a9a19886b2a128a7f9a0b4c2c7a009f5a39fa06e539ee6a9849e940df79d5350339bf6c76d9b748c6c9b124c229a7222d499d4cfb399847e5c98b1203b9866c65b97fbbb5c977d3c2a976c109497462cc6951a015d9517f2b894594ff1926d44e992144c3a9201b06590f64d148ce7822e8c3b6f6f8b5777db8b44f7918aed21de8a19418e8949d35688e389cb885f570088489d228784d4ca85865e5184c7bc74847f2aae846eeb7083af7cba
  | 7, 7 => 0xed9dd071e73b03b8e6269d33e2af65f4e13265ede1077850de8a28dade6816c1dbc68846db87de04db829e52db449c1dda962453da48a5b0d95e9d99d8474888d54851d8d5270404d4e0f7a6d300a97cd26a2f55d21051c1d184dcd3d10e6e61d0926fdecf9489d7ce10efb9cdca2ed6cd63e54bcc52fc47cbf525a8c8ef46f0c855f3d0c82dd68ec77411bfc6091edac595a012c52bd1ebc3d496f2c3241344c276dd0ec0908743bf64a170be05a9d9bd2c07aebbc1cbf0ba29a772ba214cf7b9b39c35b8a38d36b80fa83bb6e6e40ab6c32de6b4908f37b371cc0db31b59d9b30aff43b1b8988bb15536fcafa6bb21aeb7af00ae73ab0eacfc53abacf264df
  | 7, 8 => 0xfcbb7f84fc7bb2adf9611f2bf93d9d98f5d4fae7f3a84ae2f243b004eff000bc
  | 8, 0 => 0x7ac4db557258b1b548f420993e4ac20938a7f43a026c869b
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0xa2980409453008168a60102540c9201a2980409453008140064081800c0103
  | 5, 0 => 0x40000000c00000020000000200190207491008040000001001001030000000800000014000000180000005a80824014d1008069286100b24c8201a498040000000008000000100104102a4880402c13008040000001800c910100000003412108040000002d3484200a880c400c9210802a02090000000004000000094c1048000084081b14c42010008220350104805826010080000003000000060000000c0000002800c0103000000020000000c0000000801001050020820481200806a220100d14c0201429084020031441000000005344020000000000852108018a6210010440201a408240000000008000000100000001
  | 5, 1 => 0x190206000000069a2010080000000a6a104000000000c0084081d304120100000009481048040062882000411000000000a00314414006408180000002208804000000000aa04290080000003a8182402c531080000000005304120000000000000000000000002d3484201a6880400003144140080082540c920100000003412108000060082800000000018020800400410822010052440201000000074d1008029a84100d348420000208204004104080000001800000000000000b50324802a02090080000004002082040032440292601000000000100192202000000069a4010053508201a810a4034d1008069a4210000000003
  | 5, 2 => 0x2000000040000000000000050000000241100801826010053041200002082040000000000000010000000400000008003204080000002b04c02000000000b491008000000001d2440200a6880401493008029220100d3440201000000014d1008040000001800000010000000400000012a02090080000003a688040000324406926010080000003000000020000001400000008000000284992402000000018a62100800000000000000ac1300806a042900b04c020100000000c9204800000000153440200a69084014d42080000000008000000100000005491008000080081d34402000000000a00000014000000080000005
  | 5, 3 => 0x80042040ea042900800000020000000a0000000c000000100000003000000080000000e9220100000000050000000741210802a0609009044020000200206000000000064880531012000000000ac93208000000002000c91010018020800000014000000210440201000000095010480400600818000000000200206411008069a2010000100103001882040030040c000000100000001000000060031040a922010090440200000000060000001400000010000000540900400003244068a6010000000002001922020000000c0000001d3440200a0908401503248040000001000000012088040200000000000000200000000
  | 5, 4 => 0x210205503248040082081000000050000000800000016a060900504842010021020600000000000000280000005001822000000001502401008000000400000006000000080064081540c92000000000950104800008408253440201002002060000000c0000000800000000000000a8521080000000015204120000180208411008040000002000c01030000000400000002a02090080000000000000020040040c00800818000000300000007412108040000002800000020000000441100806a060900000c0105649024020000000800000018010810400000008000000100000001800000030000000b4c1048069260100800c0103
  | 5, 5 => 0x1802074d420804000000100000005a810a403453008000064081000c8102a298040200314415926410000000003000000080000000d02401005244020000200207511008050240100800c51040018020600000000000000000000004a40824020000000a9a20100000000020000000a41100800006208100108103a0908402000000088220100d0484201208804020000001400840812048020100000009412108029a40100b04c0200a8082400411008000060880800000010000000a000000000060081a0480200a69084034943080000800818000000500000006000000000084082000c51050000000a0030040c006408100000004
  | 5, 6 => 0x400314416926010000000002000000080000001000000000000000400200206002144050240100514802000000000a0000000ea06490080000000000000034d4208028a6010080000005a818240000000010006008180000004000000000000000e8a60100800c510500000008000000010a4210000000001a408240000000008006008253508200001902060000000000600828000000000000003444248000000001000c9100a29804080000000c000000000108103001902074d1008059264100d24402000000000200000008000000280000001a2980400000000100000002b14c42010018a2080000000e824210000041100
  | 5, 7 => 0xc000000054480200629884020000000d0a4210000000002a4082401491008000000001514c0201a298040200400410006288252440201a498040150304800000000100000001a6082402000000148220100000c910100000004000000098a62100324c8201a4980403453008028a60102204802000018a20a000000169220100000000050021020b49300806a240900324c8200000000055130080000000018000000400000006c93208000000001800c8103a6908402000000140084081534402010000000a00000008000000000000000000000080000000c0000001b04c0200a6880402812008050a42100d2041201
  | 5, 8 => 0x54121080000000015244020100000004003004100000002800000000018a20a00000014000000000000002a4880401453008040000000d24402010018a20b503248000000001d2440200000000048521080400000020000000300000004c53108069a4210080000002a60824020000001288809000000000320880402000000169820900800000030000000a0042041000000020000000362988401493008040080082424c9200429084034c104800000000000000003a4880403513208000000002d344020000000005491008040000001524c020000000004000000098a6210080108103a290040285210802902090000000000
  | 5, 9 => 0x8000000100000003609804000000000c0000001000000020018a20b4d210802a2421003248120000192200411008000084081800000030000000000300412a0429000000000300000004004204080000001800000000000000b511008000000001b04c020000000006000000080020880b2484200
  | 6, 0 => 0x18a20200000014000000100000005a6880400000000080042880000021000000000a0000000800000000000a101001822000000001000000008000000200000002000000140000002000000030001c2000021040400000010000000300000006002144018260100000c910100000006002044000000002800000000000000800310400000000100000004a6a1040000000004004088080085100000000040000000c002008000012100000000020000000800000018000000300000000003004000000001d24c020000000004c53108050a421008000000300108200000000140000001800000030008220348104804000000080000001
  | 6, 1 => 0x20000001400640818000000500210204004104080064080b14c42000000000a0000000aa0209000008410000000002000000080009080800000030000000a0000000c00208808000000000000002000384000060082800000030000000a0000000400000020000000200000006000000040000001800000020000000600000010000000100000003000000040000001000000020000000200000006000000029a201000010410200000008000000080020080524c0201001882040000000a922010080000004000042020021440400000010000000500000004000000140000001800000000000000a00000014000000180000004
  | 6, 2 => 0xa6082402002044018a6210080080101000000060000000000000015244020000000000000000080000002000000040010a200000284040000002d04842010000000200000008006008180000005208804020000000800000018010810300000008004304040000002000c41000000420200104400000000280000000a818240200300400000000280000005000042020000000c00000018000000100000006000000140000001800021000001420200000008000000180000005a819240200000008002008080000002000000020041040400000020000000400000006000000140000000000000020000000800000010008008080002101
  | 6, 3 => 0xc20000000008002008000000002000000040000000800000020000000400000006000000080000000d2440201000000080030040c00000010008110100000006000000100007080d40c12000000000a0000000c000000080000002000000060010440400000010000000400000009412108000000000000c8102a4082402000000040060880000000000000000841100800000000200000004001022000000000c0064880800851006499040200000008000308080000004000000040042040c0062080800000000000000a0040040c0000001000c91000000000a000000000000000800000036490240200000008000000200000001
  | 6, 4 => 0x14202000000140000002800000050000000400300400000308080000001000000080000000800000008008110000004200000000140000001800000030000000600000004000000200084101000000040000000c00000000000000400000007502148040084080000000020000000400000010000000100000005a6082400000000040000001000000000000000a00400400000000200000002000000060000000c000708080000002002082020000000c000000180000002000000060042040c00840800000000000000004000000080000001800c810000000000001044040000000000061000000000a00000010000000180000002
  | 6, 5 => 0xc2014d21080000428808000000200000006000000040084080000c51040000000a00000004000000100000005000042000000000800820810000000300082200000000000000002a048020000000004000000140000000514c02010020020000100400006088080000003a4880400003244040000000800000050000000400000010000000100000001000000080000000a9a421000000000500000004000084000060880000000050000c2035032480698209008000000400000008000000140000001000000010000000400008404000000100000000000042020040040400000008000000400000000000000140000000000c4100
  | 6, 6 => 0x400000008002008080104100a6a10400000000080000002000c91010000000800104404000000280041100001802014d2008040000000000000050000000a00000008006408080000000000000054530080000000010004110100000007501048000000001304c0200000822020000000800030800001210100000006000000040000000800000040000000800038404000000000000000000042014d100804000000100000002a090840000000008000000121484201000000000032440502401008000000400082200001044000020080800021000000000a000000080000001800000020000000a41100800000000200000005
  | 6, 7 => 0x80031040400608800010010000000000001044000000002540c9201000000040000000c0000002304c0201001822000000000c0000002800000020000c20000000004000000080000003000000040000000d9264100d40852010000000600000008000000080081101a6a10400000000100000002000000050000000800310408008608080000005a68804000000000c0084081800c010160980400000000080000002000c1100002002094d1008000000002000000020000c2014d21080400000020000e10000082200000000140000000001081010000000a000000140000000204802000001420000000008000000000000001
  | 6, 8 => 0xa09084000031440400000008000000200192200000384040000000800000020000000000000000000000280000004000000060000000c0000002800c510020880400000000140000001800000040000000a00000010000000100000001a2980402003244000000000000000040000000a0000000e982090080000004000000020010040000070808000610000014201412108000082080800000000000000600000010000000000000003000000060000000800648800000000220880400000000080000002000061010000c2020000000e9a20100000000010000000a000000000000001000000050000000600000008000000200000000
  | 6, 9 => 0xa0000000800408805404120000000000000000100000000800000030000000400000008006088000000002429084020010040400600805204120100212202000000080000000800000030000000a00000000000000100000005000000054d1008040000002800c910000000006000000080000001000000030000000600000000000000100002101000000060000000000000018000000100000008000000100000002000000030000000a0000000c0009080000000030000000400000008000000280000002000000000000000c00000010000000200100200000184000084081000841010000000800000014000000100000003
  | 6, 10 => 0x40000000c0007080000021000000000a00100404000000200000003002102020000000c0000002904402000000000600000008000108080000003000000080000000800000000000000200000006000000100000001800c11010019220000038402a06090000006101000822020000000c0000001000000020000000800008404000000080000002a498040200000014000000100000003000000000000000800600818000000542908401502148069020900000000050000000200000008000000100000002000000020000000c00000018000000300014202000000100000001800000020000000600000008000000080000005
  | 6, 11 => 0x80000000c000000200002101001922000000000800000010000000200000000000000080042880000411000000c2020000001400000020000000200000004000000080062880314c4201409004000000001000640810000000300000006000000140000001800000020000000a000000140000001540c920000000006000000080000001800000020000000600000000006288080000005000000040000001400070808000e101000000080000000c0000001000061000000000400000014000000280006100a81824020000000800000018000a10100000008000000140000002d34842000019220200000014000000100000004
  | 6, 12 => 0xa000000080000002800851000000000600000011926410000000004000000075010480000640818000000300208202000000080000002304c020000000000000000100000001800000050000000a0000001400000020000000000000000001044040000000000061010018a208000000029220100d348420100000000000000140000001800000040000000800410408000108000000001000000020000840400000018000e1000000000000000004000000080040100000242000000000a92601008000000500000006003204080003080800000030018a200812008000000000800000000018a20000400400006088080000005
  | 6, 13 => 0x94520080000000011044020000000000000000100005080800c0103000042000000000c0000001d14c020000000008000000040000001d3041201000000040000000c00000018000000200000006000000140000002d40c92010000000ac53108000000002000000020000000a0003840400000020008010000102200000000080000002304c0201a298040000000008000308080000003000000020000000c000000180000003a68804015010480000628808000000300000006000000100000001b24c82000001420149100800006008180000003000000000000000c0000001000000030000000400000008006288080000005
  | 6, 14 => 0x40003840400000020000000000000004000000140000001000061000018a2000000000c00628820000000200218200003144000001080000061010000000a00018404000000000000000000000000000000800000025444020100082202000000100001080a14842000000000000008404000000052041200000000060000001000000018000000100000006003144000000002b24842000021020400018400000000080000001001002020000000aa0649000000000000000006000000140000001800021000000000600000014000000000000003002122020020440000800800000e1000000000200018402824210000000001
  | 6, 15 => 0xa000000040000001800000040010a200003244000000001000c11010000000400314414000000280000001000000060030040c00000018000000200000004000000100000001000121000000000000028400000000180000002000000060000000c00428808000000300000006000000000000002800000030000000a000184000000002000000050018a20200314406a042900800000050000000a00008400000000280000005a4980400000084040000001000000000000000a0001840292201000000e1010000000000000012a042900800000050000000a000000080000001000000030000000a0000000c000000280000003
  | 6, 16 => 0x2082000000000aa04290000000005000000060000000800000008000000300000006000000080000001535082000000000549100800006488000000002000000040000000c00808808000000000000006000000080000000000000050000000681200800000000180085101001002020003840000000000000000100000008000000080000001800c810000000006004304040000001000c110000000006002004000020880b14c4200000000060000000c000000180000001000000060000000800000000000a10100000003503248040000002000000050000c20200200400000000100000002002082000000000000848800000a100
  | 6, 17 => 0x40000000c00000018004010000000004002144000005080104402000000000600000008000000080000004a4a18402000000080000002000000050000000600000008000000100000004001882020000000c0000002800000040000000745300800000000100000003a60824000000000c0062080800000020000000600000004000000100000000000000060000000c00000018000000200000000c93208000000002d40412000000000a000484000000001000000020000420200000010000000180000005000000040000000c00030808000000100000006000000080000002800000040018820000320404000708080000004
  | 6, 18 => 0x20000000c000000180000003000000040000000c00800800000000300000006003244040000001800000050020820000300400002008080000003000000080000000800000010000000300000004000000080082080000000020000000a0030440400000010000000300000008000000000000001000000030021820000400410006488000000002000000060000000a926010000000002000802000000001400000010000a101000000074d420806a060900000c110000000004000000080000001000000010000000600000000000000100000002000000060000000c0000001800000020000000485210802902090000000002
  | 6, 19 => 0xa6908400002044000000001800000020000000600000010000000200000002a81824000000000c000000100000002000000040000000800200800000000000000004000000080080880000000030000000600000008006488000040100000000040000000c0009080800000020000000400410400004208080000002000000040000000c000000180000002000000040000001400000018000000300000004000000080000001800000030000000600000010000308080000002000142000021040000648800000000200000004003004040000001000000020000000800000010000000180101101000000060000000c0000001000c0104
  | 6, 20 => 0x8000000080000001000000030000000600000008000000180000003
  | 7, 0 => 0x8003044040042880000000030001c202004304040000001000c010000000004000084000000001000000020000000400000000000000100000003001922000000000400000020004010000182202004004040005080800000020019020200000004000108000000002000242020000000000840800000000300000008003044000000001000000010000000a003244000000002801001000008020000000004000000100000000000000040004840000428808000e101000000080000000c000000080000001000000020000000800608800000000000000006000000100040880000000000000000400000008000508000000000
  | 7, 1 => 0x6002104000062080000000020000000a0000000c0000000800000000000000600320404000000000000000000000060000000c000908080000002000000000000000400030808000000100000000000000140000001800000000000000a0000000c000108080000002000000020021040000000018000000300082200000000000000000000000010010a2020000000000000010000000000000006000000080020880000000000000000a00038400000000180000000000000060000000000648808000000300000002001004040000001800000010018020000000014000000200081101001882020000000c000000180000001
  | 7, 2 => 0x600000014000708080000002000000000000000000408800000a1010000c200000184000060880000000020000420000000000000000180000005000000080000000c00000000000000000000000000000080000001000811000000000400000010000308080000002000000000000000c00010808000a10000000002000000080020880000000030000000600000004000000080000002000000040000000400420808000000200004200000000080000000800c410100000002000000080000001000000020000420200000004000000000006100002082020031440400860808000a1010000000400000004000000200006100
  | 7, 3 => 0x14200000000080000001000801010000000400000010000000200000004000000020000000000000010000000200004200000284040000001000c01000019220200000004002008080108100001022020003840000000018000000300000006000000100000001000000000000000a004004000000001000c5100000000060000000c0000000800000010000000600008400000000100104101001822020003840000000018000000300000002000000040084080000000030000000200000000000000200000003000000000032440000000008000000000000004001004000000000000000020018a20200000008000000180000003
  | 7, 4 => 0xc2000021440400000018000210000000004000000080000002800000040000c20000000008008408080002100000000040000000c000000180006100000000000010440400000010000000000000004004304040000001800000030000c20000210404000000080000001001922000000000000000018000000100200202000000100000001801041010002420200000010000000080041100000000040000000c0000000000000020001c20200200400000000180002101000000040000000c0000001800c5100000000020000000800208800000000100000004000000080060080800000030010a20200000004000000080000001
  | 7, 5 => 0x6000000040000000000000030010020000000008000508000000001000000000000000800010800000e100001882020000000c0005080000000020000000400000000000000080000003000000020000000c0040880800000030021820200000004000000180000000000000080000000c0000001000c5100000000000000000c000000000000000000000060000000800030808000000200000004003204040042880000c910100000006000000000062880000811000000000800000010000908000000003000000020001840400000008000000200000008000000140000001000000010000000a00000008000000080000000
  | 7, 6 => 0x400314400008208000000004000000000000000c00000018000000300000004003204000000000000000030000000600000000000000100000001000000040000000800030800008510000000002000084000000001800000040000000600000008000000100000002000000080000000c0000001000000000000000000000010000308000000000000000060000000c00000008000000200000004004104040000001800000020000000a0000000c000000100000000000822000003840000000018000000300000004000000140000001000000020000000a0000000c0000001800801000000000a00000004000000100000003
  | 7, 7 => 0x6002104000000001000000030000000800000010000000000000003000000060040040000000010000000200000004003004000000002800000030000000400000004000000180000003000000040000000c00648800000000300080200000000080000001000000020000000400304400000000100000002000000060000000800000010000000100000008000284000000001000000030001c200000000080000001000000020000000400200400002008000000003000000060000000c00070800000a10000000008000000100000000800c410000000000000000000000000800000040000000400000000000000100000002
  | 7, 8 => 0x6000000080000000000000030000000800000000000000100000002
  | 8, 0 => 0x800000000000000200000000000000000000000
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
  | 3 => 7
  | 4 => 102
  | 5 => 568
  | 6 => 1049
  | 7 => 453
  | 8 => 27
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 8
  | 5 => 607
  | 6 => 1288
  | 7 => 520
  | 8 => 6
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 7), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 7), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 6), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 6), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 469, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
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
private theorem tagChecked_468 : ∀ i, 468 ≤ i → i < 469 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 1 468 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 469 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48))) (range_split (range_split tagChecked_60 tagChecked_72) (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)))) (range_split (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168))) (range_split (range_split tagChecked_180 tagChecked_192) (range_split tagChecked_204 (range_split tagChecked_216 tagChecked_228))))) (range_split (range_split (range_split (range_split tagChecked_240 tagChecked_252) (range_split tagChecked_264 (range_split tagChecked_276 tagChecked_288))) (range_split (range_split tagChecked_300 tagChecked_312) (range_split tagChecked_324 (range_split tagChecked_336 tagChecked_348)))) (range_split (range_split (range_split tagChecked_360 tagChecked_372) (range_split tagChecked_384 (range_split tagChecked_396 tagChecked_408))) (range_split (range_split tagChecked_420 tagChecked_432) (range_split tagChecked_444 (range_split tagChecked_456 tagChecked_468))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 7 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 7 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → dat.check 3 i = true := z3_0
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 102 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 6 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 102 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 (range_split z4_84 z4_96))))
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
private theorem z5_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_564 : ∀ i, 564 ≤ i → i < 568 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 4 564 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 568 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split z5_108 (range_split z5_120 z5_132)))) (range_split (range_split (range_split z5_144 (range_split z5_156 z5_168)) (range_split z5_180 (range_split z5_192 z5_204))) (range_split (range_split z5_216 (range_split z5_228 z5_240)) (range_split z5_252 (range_split z5_264 z5_276))))) (range_split (range_split (range_split (range_split z5_288 (range_split z5_300 z5_312)) (range_split z5_324 (range_split z5_336 z5_348))) (range_split (range_split z5_360 (range_split z5_372 z5_384)) (range_split z5_396 (range_split z5_408 z5_420)))) (range_split (range_split (range_split z5_432 (range_split z5_444 z5_456)) (range_split z5_468 (range_split z5_480 z5_492))) (range_split (range_split z5_504 (range_split z5_516 z5_528)) (range_split z5_540 (range_split z5_552 z5_564))))))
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
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1020 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1020 : ∀ i, 1020 ≤ i → i < 1032 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1020 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1032 : ∀ i, 1032 ≤ i → i < 1044 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1044 : ∀ i, 1044 ≤ i → i < 1049 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 5 1044 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1049 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 (range_split z6_72 z6_84)) (range_split z6_96 (range_split z6_108 z6_120)))) (range_split (range_split (range_split z6_132 z6_144) (range_split z6_156 (range_split z6_168 z6_180))) (range_split (range_split z6_192 (range_split z6_204 z6_216)) (range_split z6_228 (range_split z6_240 z6_252))))) (range_split (range_split (range_split (range_split z6_264 z6_276) (range_split z6_288 (range_split z6_300 z6_312))) (range_split (range_split z6_324 (range_split z6_336 z6_348)) (range_split z6_360 (range_split z6_372 z6_384)))) (range_split (range_split (range_split z6_396 z6_408) (range_split z6_420 (range_split z6_432 z6_444))) (range_split (range_split z6_456 (range_split z6_468 z6_480)) (range_split z6_492 (range_split z6_504 z6_516)))))) (range_split (range_split (range_split (range_split (range_split z6_528 z6_540) (range_split z6_552 (range_split z6_564 z6_576))) (range_split (range_split z6_588 (range_split z6_600 z6_612)) (range_split z6_624 (range_split z6_636 z6_648)))) (range_split (range_split (range_split z6_660 z6_672) (range_split z6_684 (range_split z6_696 z6_708))) (range_split (range_split z6_720 (range_split z6_732 z6_744)) (range_split z6_756 (range_split z6_768 z6_780))))) (range_split (range_split (range_split (range_split z6_792 z6_804) (range_split z6_816 (range_split z6_828 z6_840))) (range_split (range_split z6_852 (range_split z6_864 z6_876)) (range_split z6_888 (range_split z6_900 z6_912)))) (range_split (range_split (range_split z6_924 z6_936) (range_split z6_948 (range_split z6_960 z6_972))) (range_split (range_split z6_984 (range_split z6_996 z6_1008)) (range_split z6_1020 (range_split z6_1032 z6_1044)))))))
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
private theorem z7_444 : ∀ i, 444 ≤ i → i < 453 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 9 444 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 453 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 (range_split z7_84 z7_96)))) (range_split (range_split (range_split z7_108 z7_120) (range_split z7_132 (range_split z7_144 z7_156))) (range_split (range_split z7_168 z7_180) (range_split z7_192 (range_split z7_204 z7_216))))) (range_split (range_split (range_split (range_split z7_228 z7_240) (range_split z7_252 z7_264)) (range_split (range_split z7_276 z7_288) (range_split z7_300 (range_split z7_312 z7_324)))) (range_split (range_split (range_split z7_336 z7_348) (range_split z7_360 (range_split z7_372 z7_384))) (range_split (range_split z7_396 z7_408) (range_split z7_420 (range_split z7_432 z7_444))))))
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
private theorem z8_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 3 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → dat.check 8 i = true := (range_split z8_0 (range_split z8_12 z8_24))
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
end Restriction14
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaeaea88eaaaea88eaaaea88eaaac888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(320265757102059730318470218759311257840, 10, 14)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312259105410070937602349108812883609736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115045

theorem PEqualNP.Outside.L_meta_115045 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259105410070937602349108812883609736 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259105410070937602349108812883609736 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312259105410070937602349108812883609736 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312259105410070937602349108812883609736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115045.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
